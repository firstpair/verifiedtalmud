import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TeachingWaterVersions
open Catalog

/- SOURCE: Berakhot 22b:6–8.
MODELING: In the sick person's case compare the two reports on whether teaching always requires the larger measure. Large means forty seah available, otherwise only the smaller treatment. Do not assign anonymous positions within the pairs. -/

def strict (teaching : Prop) (large : Prop) := ¬teaching ∨ large

def exceptional (teaching : Prop) (involuntary : Prop) (large : Prop) := ¬teaching ∨ large ∨ involuntary

def attribution7 : List String := ["ר'", "יוחנן", "וריב\"ל", "ור\"א", "ור'", "יוסי", "בר'", "חנינא", "חד", "מהאי", "זוגא", "וחד", "מהאי", "זוגא", "ארישא", "חד", "אמר", "הא", "דאמרת", "במה", "דברים", "אמורים", "לעצמו", "אבל", "לאחרים", "מ'", "סאה", "לא", "שנו", "אלא", "לחולה", "המרגיל", "אבל", "לחולה", "לאונסו", "ט'", "קבין", "וחד", "אמר", "כל", "לאחרים", "אפילו", "חולה", "לאונסו", "עד", "דאיכא", "מ'", "סאה"]
def attribution8 : List String := ["וחד", "מהאי", "זוגא", "וחד", "מהאי", "זוגא", "אסיפא", "חד", "אמר", "הא", "דאמר", "רבי", "יהודה", "מ'", "סאה", "מכל", "מקום", "לא", "שנו", "אלא", "בקרקע", "אבל", "בכלים", "לא", "וחד", "אמר", "אפי'", "בכלים", "נמי"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution7.drop 2).take 1 = ["וריב\"ל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution7.drop 3).take 1 = ["ור\"א"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution7.drop 5).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution8.drop 11).take 2 = ["רבי", "יהודה"]) else
  false

abbrev firstPair := [«rabbi-yochanan-b-napacha»,«rabbi-yehoshua-b-levi»]
abbrev secondPair := [«rabbi-elazar-b-pedat»,«rabbi-yose-b-chanina»]

theorem exceptionalTeachingCase (teaching : Prop) (involuntary : Prop) (large : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     (firstPair ++ secondPair).Nodup) ∧
    (¬(strict teaching large ↔ exceptional teaching involuntary large) ↔ teaching ∧ involuntary ∧ ¬large) := by
  refine ⟨by decide, ?_⟩
  unfold strict exceptional at *
  grind

theorem commonFailure (teaching : Prop) (involuntary : Prop) (large : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     (firstPair ++ secondPair).Nodup) ∧
    (¬strict teaching large ∧ ¬exceptional teaching involuntary large ↔ teaching ∧ ¬large ∧ ¬involuntary) := by
  refine ⟨by decide, ?_⟩
  unfold strict exceptional at *
  grind

end Talmud.TeachingWaterVersions
