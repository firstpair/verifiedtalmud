import VerifiedTalmud.Catalog
/-! 34b:8–10. The first flag marks grapes consecrated before they were trodden, the second that they were trodden after becoming impure. Rabbi Abbahu in Rabbi Yoḥanan’s name: grapes trodden and then consecrated are pure; consecrated and then trodden are impure, though their sanctity is by speech. The first flag marks sanctity by speech, the second that it counts like sanctity by a vessel. Rav Yosef: those were teruma grapes, whose sanctity by speech is like a vessel’s, so the stringency applied; for things that need a vessel, speech alone brings no stringency. -/
namespace Talmud.GrapesConsecratedAfterTreading
open Catalog

def paragraph8 : List String := ["יתיב", "רב", "דימי", "וקאמר", "לה", "להא", "שמעתא", "אמר", "ליה", "אביי", "הקדישן", "בכלי", "קאמר", "אבל", "בפה", "לא", "עבוד", "רבנן", "מעלה", "או", "דילמא", "בפה", "נמי", "עבוד", "רבנן", "מעלה"]
def paragraph9 : List String := ["אמר", "ליה", "זו", "לא", "שמעתי", "כיוצא", "בה", "שמעתי", "דאמר", "ר'", "אבהו", "אמר", "רבי", "יוחנן", "ענבים", "שנטמאו", "דרכן", "ואח\"כ", "הקדישן", "טהורים", "הקדישן", "ואח\"כ", "דרכן", "טמאין", "והא", "ענבים", "דקדושת", "פה", "נינהו", "ואפילו", "הכי", "עבוד", "רבנן", "מעלה"]
def paragraph10 : List String := ["אמר", "רב", "יוסף", "ענבים", "קאמרת", "הכא", "בענבים", "של", "תרומה", "עסקינן", "דקדושת", "פה", "דידהו", "כקדושת", "כלי", "דמיא", "אבל", "הני", "דבעי", "כלי", "בפה", "לא", "עבוד", "רבנן", "מעלה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev grapesImpure (consecratedFirst trodden : Bool) := consecratedFirst && trodden
abbrev stringencyApplies (oralSanctity likeVessel : Bool) := !oralSanctity || likeVessel

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 0).take 3 = ["יתיב", "רב", "דימי"]) else
  if p = «abaye» then decide ((words.drop 7).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 34).take 3 = ["דאמר", "ר'", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 4 = ["אמר", "רבי", "יוחנן", "ענבים"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 60).take 4 = ["אמר", "רב", "יוסף", "ענבים"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 50).take 5 = ["והא", "ענבים", "דקדושת", "פה", "נינהו"]) ∧
    (grapesImpure false t = false ∧ grapesImpure true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 70).take 6 = ["דקדושת", "פה", "דידהו", "כקדושת", "כלי", "דמיא"]) ∧
    (stringencyApplies true true = true ∧ stringencyApplies true false = false ∧ stringencyApplies false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GrapesConsecratedAfterTreading
