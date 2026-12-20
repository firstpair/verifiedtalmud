import VerifiedTalmud.Catalog
import VerifiedTalmud.WhenAPermittingActExists
/-! 10b:1. Keep the independent conditions for impurity fixed. A rule limited to the permitting act loses exactly the sanctified items with no such act, as seen against the preceding mishna’s alternatives. Rabbi Elazar gives two timings. Changing only vessel status affects the outcome solely in the absence of a separate permitting act. Thus including both classes still leaves distinct prerequisites. -/
namespace Talmud.TheProposedRestrictionOnImpurity
open Catalog

def words : List String := ["גמ׳", "מה\"מ", "דת\"ר", "יכול", "אין", "חייבין", "משום", "טומאה", "אלא", "בדבר", "שיש", "לו", "מתירין"]
def context10bp5 : List String := ["אמר", "רבי", "אלעזר", "וכי", "יש", "נוגע", "שהוא", "חייב", "הא", "כיצד", "כל", "דבר", "שיש", "לו", "מתירין", "אינו", "חייב", "עד", "שיקרבו", "מתירין", "וכל", "דבר", "שאין", "לו", "מתירין", "אינו", "חייב", "עד", "שיקדש", "בכלי"]
def context10bp2 : List String := ["ודין", "הוא", "ומה", "פיגול", "שהוא", "בידיעה", "אחת", "וקרבנו", "קבוע", "ולא", "הותר", "מכללו", "אין", "חייבין", "אלא", "על", "דבר", "שיש", "לו", "מתירין"]
def context10bp3 : List String := ["טומאה", "שהיא", "בשתי", "ידיעות", "וקרבנו", "עולה", "ויורד", "והותרה", "מכללה", "אינו", "דין", "שלא", "יהא", "חייב", "אלא", "על", "דבר", "שיש", "לו", "מתירין"]
def context10bp4 : List String := ["תלמוד", "לומר", "(ויקרא", "כב,", "ג)", "אמור", "אליהם", "לדורותיכם", "כל", "איש", "אשר", "יקרב", "מכל", "זרעכם", "וגו'", "בכל", "הקדשים", "הכתוב", "מדבר", "יכול", "יהו", "חייבין", "עליהן", "מיד", "תלמוד", "לומר", "אשר", "יקרב"]


open WhenAPermittingActExists
def restricted (hasRite offered : Bool) := hasRite && offered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context10bp5.drop 0).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem analogy (h o v : Bool) :
    ((context10bp2.drop 12).take 8 = ["אין", "חייבין", "אלא", "על", "דבר", "שיש", "לו", "מתירין"] ∧
     (context10bp3.drop 9).take 11 = ["אינו", "דין", "שלא", "יהא", "חייב", "אלא", "על", "דבר", "שיש", "לו", "מתירין"] ∧
     (words.drop 3).take 10 = ["יכול", "אין", "חייבין", "משום", "טומאה", "אלא", "בדבר", "שיש", "לו", "מתירין"]) ∧
    (restricted h o ≠ threshold h o v ↔ h = false ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> cases v <;> decide

theorem delay (h o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (context10bp4.drop 15).take 4 = ["בכל", "הקדשים", "הכתוב", "מדבר"] ∧
     (context10bp5.drop 20).take 10 = ["וכל", "דבר", "שאין", "לו", "מתירין", "אינו", "חייב", "עד", "שיקדש", "בכלי"] ∧
     (words.drop 4).take 9 = ["אין", "חייבין", "משום", "טומאה", "אלא", "בדבר", "שיש", "לו", "מתירין"]) ∧
    (threshold h o true ≠ threshold h o false ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

end Talmud.TheProposedRestrictionOnImpurity
