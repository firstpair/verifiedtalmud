import VerifiedTalmud.Catalog
/-! 37a:14. In the discussion of Rav Yosef’s comparison with Rabbi Yehoshua, test a general permission and a narrower one requiring a change of plan. Both explain the pit case. The alternative following Abaye’s challenge removes the possibility of artifice. Extending the permission then requires the general premise. -/
namespace Talmud.ArtificeAndTheLossOfProduce
open Catalog

def words : List String := ["א\"נ", "עד", "כאן", "לא", "קאמר", "ר'", "יהושע", "התם", "אלא", "דאפשר", "לאערומי", "אבל", "הכא", "דלא", "אפשר", "לאערומי", "לא"]

def context37ap14 : List String := ["א\"נ", "עד", "כאן", "לא", "קאמר", "ר'", "יהושע", "התם", "אלא", "דאפשר", "לאערומי", "אבל", "הכא", "דלא", "אפשר", "לאערומי", "לא"]
def context37ap13 : List String := ["א\"ל", "אביי", "ממאי", "דילמא", "עד", "כאן", "לא", "קאמר", "ר\"א", "התם", "אלא", "דאפשר", "בפרנסה", "אבל", "הכא", "דלא", "אפשר", "בפרנסה", "לא"]
def context37ap10 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "הא", "ר\"א", "הא", "ר'", "יהושע"]
def context37ap12 : List String := ["ר'", "יהושע", "אומר", "מעלה", "את", "הראשון", "ע\"מ", "לשוחטו", "ואינו", "שוחטו", "וחוזר", "ומערים", "ומעלה", "השני", "רצה", "זה", "שוחט", "רצה", "זה", "שוחט"]
def allowRescue (general artifice : Bool) := general || artifice
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context37ap14.drop 5).take 2 = ["ר'", "יהושע"]) else
  if p = «abaye» then decide ((context37ap13.drop 1).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context37ap10.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (general : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 4 = ["עד", "כאן", "לא", "קאמר"] ∧
     (words.drop 7).take 4 = ["התם", "אלא", "דאפשר", "לאערומי"]) ∧
    (((context37ap12.drop 10).take 4 = ["וחוזר", "ומערים", "ומעלה", "השני"]) ∧ (allowRescue general true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases general <;> decide

theorem consequence (general : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 11).take 6 = ["אבל", "הכא", "דלא", "אפשר", "לאערומי", "לא"]) ∧
    (((context37ap12.drop 10).take 4 = ["וחוזר", "ומערים", "ומעלה", "השני"]) ∧ (allowRescue general false ≠ allowRescue general true ↔ general = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases general <;> decide

end Talmud.ArtificeAndTheLossOfProduce
