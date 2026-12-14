import VerifiedTalmud.Catalog
/-! 106a:10–11. The first flag marks Rabbi Yose HaGelili’s view, the second slaughter outside. He exempts one who slaughtered outside, since only a disqualified animal was offered; the Rabbis hold him liable. The first flag marks Rabbi Yose HaGelili’s view, the second that the meat was impure. He exempts that case since only impure meat was eaten; the Rabbis answer that pure meat too becomes impure once he touches it, and hold him liable. -/
namespace Talmud.OfferingOnlyWhatIsDisqualified
open Catalog

def paragraph10 : List String := ["רבי", "יוסי", "הגלילי", "אומר", "שחט", "בפנים", "והעלה", "בחוץ", "שחט", "בחוץ", "והעלה", "בחוץ", "פטור", "שלא", "העלה", "אלא", "דבר", "פסול", "אמרו", "לו", "אף", "השוחט", "בפנים", "ומעלה", "בחוץ", "כיון", "שהוציאו", "פסלו"]
def paragraph11 : List String := ["הטמא", "שאכל", "בין", "קדש", "טמא", "בין", "קדש", "טהור", "חייב", "רבי", "יוסי", "הגלילי", "אומר", "טמא", "שאכל", "טהור", "חייב", "וטמא", "שאכל", "טמא", "פטור", "שלא", "אכל", "אלא", "דבר", "טמא", "אמרו", "לו", "אף", "טמא", "שאכל", "את", "הטהור", "כיון", "שנגע", "בו", "טמאוהו"]

def words : List String := paragraph10 ++ paragraph11
abbrev liableForOffering (yoseView slaughteredOutside : Bool) := !(yoseView && slaughteredOutside)
abbrev impureEaterLiable (yoseView meatImpure : Bool) := !(yoseView && meatImpure)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "הגלילי", "אומר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 13).take 5 = ["שלא", "העלה", "אלא", "דבר", "פסול"]) ∧
    (liableForOffering true true = false ∧ liableForOffering false true = true ∧ liableForOffering y false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 49).take 5 = ["שלא", "אכל", "אלא", "דבר", "טמא"]) ∧
    (impureEaterLiable true true = false ∧ impureEaterLiable false true = true ∧ impureEaterLiable y false = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.OfferingOnlyWhatIsDisqualified
