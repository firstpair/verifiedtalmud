import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24b:8–10. Four sin-offerings and one guilt-offering: five offerings for one eating. Rabbi Meir would add a fifth sin-offering if he carried it out on Shabbat, which the Rabbis reject as a different kind of prohibition. If an oath took effect on forbidden fat, an oath against eating dates and fat would add a fifth sin-offering-bearing prohibition to the four; the mishna’s silence is his objection. -/
namespace Talmud.FiveOfferingsThroughAnOath
open Catalog

def paragraph8 : List String := ["מתיב", "רבא", "בריה", "דרבה", "יש", "אוכל", "אכילה", "אחת", "וחייב", "עליה", "ארבע", "חטאות", "ואשם", "אחד", "ואלו", "הן", "טמא", "שאכל", "חלב", "והוא", "נותר", "מן", "המוקדשין", "ביוה\"כ"]
def paragraph9 : List String := ["ר'", "מאיר", "אומר", "אף", "אם", "היתה", "שבת", "והוציאו", "חייב", "אמרו", "לו", "אינו", "מן", "השם"]
def paragraph10 : List String := ["ואם", "איתא", "משכחת", "לה", "חמש", "כגון", "שאמר", "שבועה", "שלא", "אוכל", "תמרים", "וחלב", "מיגו", "דחייל", "אתמרים", "חיילא", "נמי", "אחלב"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev total (sin guilt : Nat) : Nat := sin + guilt
abbrev withOath (prohibitions oath : Nat) : Nat := prohibitions + oath

def inPassage (p : Person) : Bool :=
  if p = «rava-son-of-rabbah» then decide ((words.drop 0).take 4 = ["מתיב", "רבא", "בריה", "דרבה"]) else
  if p = «rabbi-meir» then decide ((words.drop 25).take 3 = ["מאיר", "אומר", "אף"]) else
  false

theorem textualCase (s g : Nat) :
    (inPassage «rava-son-of-rabbah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 6 = ["וחייב", "עליה", "ארבע", "חטאות", "ואשם", "אחד"]) ∧
    (s = 4 → g = 1 → total s g = 5) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (p o : Nat) :
    (inPassage «rava-son-of-rabbah» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 40).take 3 = ["משכחת", "לה", "חמש"]) ∧
    (p = 4 → o = 1 → withOath p o = 5) := by
  refine ⟨by decide, ?_⟩
  unfold withOath
  omega

end Talmud.FiveOfferingsThroughAnOath
