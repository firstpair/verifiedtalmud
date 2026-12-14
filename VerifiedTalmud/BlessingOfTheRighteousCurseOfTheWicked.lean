import VerifiedTalmud.Catalog
/-! 38b:10–11. The flags mark a blessing and the righteous. Blessing the righteous implies cursing the wicked, and cursing the wicked implies blessing the righteous; God blesses Abram after the verse on the wicked men of Sodom. For even one, since “good” in “the light, that it was good” means a righteous person. -/
namespace Talmud.BlessingOfTheRighteousCurseOfTheWicked
open Catalog

def paragraph10 : List String := ["(אמר)", "ר'", "אלעזר", "מברכתן", "של", "צדיקים", "אתה", "למד", "קללה", "לרשעים", "ומקללתן", "של", "רשעים", "אתה", "למד", "ברכה", "לצדיקים", "מברכתן", "של", "צדיקים", "אתה", "למד", "קללה", "לרשעים", "דכתיב", "(בראשית", "יח,", "יט)", "כי", "ידעתיו", "למען", "אשר", "יצוה", "וגו'", "וכתיב", "בתריה", "(בראשית", "יח,", "כ)", "ויאמר", "ה'", "זעקת", "סדום", "ועמורה", "כי", "רבה"]
def paragraph11 : List String := ["ומקללתן", "של", "רשעים", "אתה", "למד", "ברכה", "לצדיקים", "דכתיב", "ואנשי", "סדום", "רעים", "וחטאים", "לה'", "וה'", "אמר", "אל", "אברם", "אחרי", "הפרד", "לוט", "מעמו", "(אמר)", "ר'", "אלעזר", "אפי'", "בשביל", "צדיק", "אחד", "עולם", "נברא", "שנאמר", "(בראשית", "א,", "ד)", "וירא", "אלהים", "את", "האור", "כי", "טוב", "ואין", "טוב", "אלא", "צדיק", "שנאמר", "(ישעיהו", "ג,", "י)", "אמרו", "צדיק", "כי", "טוב"]

def words : List String := paragraph10 ++ paragraph11
abbrev inferred (blessing righteous : Bool) := blessing == righteous
abbrev worldCreated (righteous : Nat) (good : Bool) := good && 1 ≤ righteous

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["ר'", "אלעזר"]) else
  if p = «abraham» then decide ((words.drop 62).take 1 = ["אברם"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 3).take 7 = ["מברכתן", "של", "צדיקים", "אתה", "למד", "קללה", "לרשעים"]) ∧
    (inferred b b = true ∧ inferred true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 70).take 6 = ["אפי'", "בשביל", "צדיק", "אחד", "עולם", "נברא"]) ∧
    (worldCreated (n + 1) true = true ∧ worldCreated 0 true = false) := by
  refine ⟨by decide, ?_⟩
  simp [worldCreated]

end Talmud.BlessingOfTheRighteousCurseOfTheWicked
