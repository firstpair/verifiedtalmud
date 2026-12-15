import VerifiedTalmud.Catalog
/-! 8a:14–15. Meaning 1 is burial (Rabbi Yoḥanan, with Rabbi Ḥanina’s verse and Rabba bar Rav Sheila’s saying; plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama), 2 is the bathroom (Mar Zutra), 0 any other reading. In the West they say Mar Zutra’s interpretation is better than all the others; the rank encodes that preference. -/
namespace Talmud.TimeOfFindingIsBurialOrTheBathroom
open Catalog

def paragraph14 : List String := ["ר'", "יוחנן", "אמר", "לעת", "מצא", "זו", "קבורה", "א\"ר", "חנינא", "מאי", "קרא", "(איוב", "ג,", "כב)", "השמחים", "אלי", "גיל", "ישישו", "כי", "ימצאו", "קבר", "אמר", "רבה", "בר", "רב", "שילא", "היינו", "דאמרי", "אינשי", "ליבעי", "אינש", "רחמי", "אפילו", "עד", "זיבולא", "בתרייתא", "שלמא"]
def paragraph15 : List String := ["מר", "זוטרא", "אמר", "לעת", "מצא", "זה", "בית", "הכסא", "אמרי", "במערבא", "הא", "דמר", "זוטרא", "עדיפא", "מכלהו."]

def words : List String := paragraph14 ++ paragraph15
abbrev meaningOf (p : Person) : Nat := if p = «rabbi-yochanan-b-napacha» then 1 else if p = «mar-zutra» then 2 else 0
abbrev rank (p : Person) : Nat := if p = «mar-zutra» then 3 else if p = «rabbi-yochanan-b-napacha» then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 7).take 2 = ["א\"ר", "חנינא"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 22).take 4 = ["רבה", "בר", "רב", "שילא"]) else
  if p = «mar-zutra» then decide ((words.drop 37).take 2 = ["מר", "זוטרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 3).take 4 = ["לעת", "מצא", "זו", "קבורה"]) ∧
    (meaningOf «rabbi-yochanan-b-napacha» = 1 ∧ meaningOf «mar-zutra» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «mar-zutra» = true ∧
     (words.drop 47).take 4 = ["הא", "דמר", "זוטרא", "עדיפא"]) ∧
    (rank «rabbi-yochanan-b-napacha» < rank «mar-zutra» ∧ rank «rabbi-chanina-b-chama» < rank «mar-zutra») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TimeOfFindingIsBurialOrTheBathroom
