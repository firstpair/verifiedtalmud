import VerifiedTalmud.Catalog
/-! 118a:12–13. The flag marks that the person disparages the Festivals. In the name of Rabbi Elazar ben Azarya he is as one who worships idols, since “you shall make no molten gods” is followed by “the Festival of Matzot you shall keep”. Three: one who speaks slander, one who accepts it, and one who testifies falsely against another; each counts one. -/
namespace Talmud.SlanderersAndDisparagersOfFestivals
open Catalog

def paragraph12 : List String := ["ואמר", "רב", "ששת", "משום", "ר\"א", "בן", "עזריה", "כל", "המבזה", "את", "המועדות", "כאילו", "עובד", "ע\"ז", "שנאמר", "(שמות", "לד,", "יז)", "אלהי", "מסכה", "לא", "תעשה", "לך", "וכתיב", "בתריה", "את", "חג", "המצות", "תשמור"]
def paragraph13 : List String := ["ואמר", "רב", "ששת", "משום", "ר\"א", "בן", "עזריה", "כל", "המספר", "לשון", "הרע", "וכל", "המקבל", "לשון", "הרע", "וכל", "המעיד", "עדות", "שקר", "בחבירו", "ראוי", "להשליכו", "לכלבים", "שנאמר", "(שמות", "כב,", "ל)", "לכלב", "תשליכון", "אותו", "וכתיב", "בתריה", "(שמות", "כג,", "א)", "לא", "תשא", "שמע", "שוא", "וקרי", "ביה", "לא", "תשיא"]

def words : List String := paragraph12 ++ paragraph13
abbrev likeIdolatry (p : Person) (disparagesFestivals : Bool) : Bool := decide (p = «rabbi-elazar-b-azaryah») && disparagesFestivals
abbrev thrownToDogs (speaks accepts testifiesFalsely : Bool) : Nat := (if speaks then 1 else 0) + (if accepts then 1 else 0) + (if testifiesFalsely then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 5).take 2 = ["בן", "עזריה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 7).take 6 = ["כל", "המבזה", "את", "המועדות", "כאילו", "עובד"]) ∧
    (likeIdolatry «rabbi-elazar-b-azaryah» d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 36).take 13 = ["כל", "המספר", "לשון", "הרע", "וכל", "המקבל", "לשון", "הרע", "וכל", "המעיד", "עדות", "שקר", "בחבירו"]) ∧
    (thrownToDogs true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlanderersAndDisparagersOfFestivals
