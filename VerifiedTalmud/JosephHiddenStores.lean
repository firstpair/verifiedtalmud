import VerifiedTalmud.Catalog
/-! 119a:11. Rabbi Ḥama distinguishes two recipients in the story of Joseph’s stores, Korah and Antoninus son of Asveirus. If the revealed stores and the reserve account for all three, precisely one store remains for the righteous. -/
namespace Talmud.JosephHiddenStores
open Catalog

def words : List String := ["אמר", "רבי", "חמא", "(בר)", "חנינא", "שלש", "מטמוניות", "הטמין", "יוסף", "במצרים", "אחת", "נתגלה", "לקרח", "ואחת", "נתגלה", "לאנטונינוס", "בן", "אסוירוס", "ואחת", "גנוזה", "לצדיקים", "לעתיד", "לבא"]

def found : List Person := [«korach»,«antoninus1»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chami-b-chaninah» then decide ((words.drop 1).take 4 = ["רבי", "חמא", "(בר)", "חנינא"]) else
  if p = «joseph» then decide ((words.drop 8).take 1 = ["יוסף"]) else
  if p = «korach» then decide ((words.drop 12).take 1 = ["לקרח"]) else
  if p = «antoninus1» then decide ((words.drop 15).take 1 = ["לאנטונינוס"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chami-b-chaninah» = true ∧
     inPassage «joseph» = true ∧
     inPassage «korach» = true ∧
     inPassage «antoninus1» = true ∧
     (words.drop 5).take 5 = ["שלש", "מטמוניות", "הטמין", "יוסף", "במצרים"] ∧
     (words.drop 10).take 8 = ["אחת", "נתגלה", "לקרח", "ואחת", "נתגלה", "לאנטונינוס", "בן", "אסוירוס"]) ∧
    (found.Nodup ∧ found.length = 2 ∧ «joseph» ∉ found) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-chami-b-chaninah» = true ∧
     inPassage «joseph» = true ∧
     inPassage «korach» = true ∧
     inPassage «antoninus1» = true ∧
     (words.drop 18).take 5 = ["ואחת", "גנוזה", "לצדיקים", "לעתיד", "לבא"]) ∧
    (found.length + n = 3 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [found]
  omega

end Talmud.JosephHiddenStores
