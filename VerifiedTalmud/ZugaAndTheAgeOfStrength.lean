import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28a:12. Separate the death of Rav Huna from the teaching offered to the concerned sages. Use completed years and the aligned explanation of strength as eighty. -/
namespace Talmud.ZugaAndTheAgeOfStrength
open Catalog

def words : List String := ["רב", "הונא", "נח", "נפשיה", "פתאום", "הוו", "קא", "דייגי", "רבנן", "תנא", "להו", "זוגא", "דמהדייב", "לא", "שנו", "אלא", "שלא", "הגיע", "לגבורות", "אבל", "הגיע", "לגבורות", "זו", "היא", "מיתת", "נשיקה"]

abbrev roles := («rav-huna»,«zuga-of-hadayeiv»)
abbrev later (age : Nat) := 80 ≤ age

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «zuga-of-hadayeiv» then decide ((words.drop 11).take 2 = ["זוגא", "דמהדייב"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «zuga-of-hadayeiv» = true ∧
     (words.drop 0).take 5 = ["רב", "הונא", "נח", "נפשיה", "פתאום"] ∧
     (words.drop 9).take 4 = ["תנא", "להו", "זוגא", "דמהדייב"]) ∧
    (roles = («rav-huna»,«zuga-of-hadayeiv») ∧ «rav-huna» ≠ «zuga-of-hadayeiv») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «zuga-of-hadayeiv» = true ∧
     (words.drop 13).take 13 = ["לא", "שנו", "אלא", "שלא", "הגיע", "לגבורות", "אבל", "הגיע", "לגבורות", "זו", "היא", "מיתת", "נשיקה"]) ∧
    (¬ later n ∧ later (n+1) ↔ n = 79) := by
  refine ⟨by decide, ?_⟩
  unfold later
  omega

end Talmud.ZugaAndTheAgeOfStrength
