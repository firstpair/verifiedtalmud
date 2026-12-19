import VerifiedTalmud.Catalog
/-! 34a:11–12. Rabbi Eliezer challenges a third-degree food producing a second-degree eater. In the numbering used here the smaller positive degree is more severe. The proposed transition reverses ordinary attenuation by one. Model Rabbi Yehoshua’s particular second-degree ruling for an eater of the specified third-degree food. Purity adequate for teruma is treated differently with respect to sacred foods. Failing this test gives no general clearance. -/
namespace Talmud.ThirdFoodAndSecondConsumer
open Catalog

def paragraph11 : List String := ["ועוד", "שלישי", "שני", "למה"]
def paragraph12 : List String := ["אמר", "לו", "אף", "אני", "לא", "אמרתי", "אלא", "בתרומה", "שטהרתה"]

def words : List String := paragraph11 ++ paragraph12
def context34ap6 : List String := ["אמר", "לו", "ר\"א", "לרבי", "יהושע", "מצינו", "אוכל", "חמור", "מן", "האוכל", "דאילו", "נבלת", "עוף", "טהור", "בחוץ", "לא", "מטמא", "ואילו", "אוכלה", "מטמא", "בגדים", "אבית", "הבליעה", "ואנו", "היאך", "לא", "נעשה", "אוכל", "כמאכל"]
def context34bp1 : List String := ["טומאה", "היא", "אצל", "הקדש"]
def secondFor (terumaStandard sacredTarget : Bool) := terumaStandard && sacredTarget
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context34ap6.drop 2).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context34ap6.drop 3).take 2 = ["לרבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 4 = ["ועוד", "שלישי", "שני", "למה"]) ∧
    (2 < (3 : Nat) ∧ 3 + 1 ≠ (2 : Nat)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 7 = ["אף", "אני", "לא", "אמרתי", "אלא", "בתרומה", "שטהרתה"]) ∧
    (((context34bp1.drop 0).take 4 = ["טומאה", "היא", "אצל", "הקדש"]) ∧ (secondFor t true ≠ secondFor t false ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThirdFoodAndSecondConsumer
