import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96a:1–2. Model the reported event only. The parallel in Yoma 21a names Rav Shemaya at Kalnevo. Count the shards from any batch after complete absorption. Assume no other removal route and no more absorption than breakage. -/
namespace Talmud.KilnsAndShardsInTheCourtyard
open Catalog

def paragraph1 : List String := ["אלא", "קדירות", "של", "מקדש", "אמאי", "(אמר", "רחמנא)", "ישברו", "נהדרינהו", "לכבשונות", "א\"ר", "זירא", "לפי", "שאין", "עושין", "כבשונות", "בירושלים"]
def paragraph2 : List String := ["אמר", "אביי", "וכי", "עושין", "אשפתות", "בעזרה", "אישתמיטתיה", "הא", "דתני", "שמעיה", "בקלנבו", "שברי", "כלי", "חרס", "נבלעין", "במקומן"]

def words : List String := paragraph1 ++ paragraph2
abbrev remaining (broken absorbed : Nat) := broken - absorbed

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 11).take 1 = ["זירא"]) else
  if p = «abaye» then decide ((words.drop 18).take 1 = ["אביי"]) else
  if p = «rav-shemaya» then decide ((words.drop 26).take 1 = ["שמעיה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-shemaya» = true ∧
     (words.drop 10).take 7 = ["א\"ר", "זירא", "לפי", "שאין", "עושין", "כבשונות", "בירושלים"] ∧
     (words.drop 17).take 6 = ["אמר", "אביי", "וכי", "עושין", "אשפתות", "בעזרה"] ∧
     (words.drop 25).take 8 = ["דתני", "שמעיה", "בקלנבו", "שברי", "כלי", "חרס", "נבלעין", "במקומן"]) ∧
    (remaining n n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold remaining; omega

theorem consequence (a n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-shemaya» = true ∧
     (words.drop 28).take 5 = ["שברי", "כלי", "חרס", "נבלעין", "במקומן"]) ∧
    (a ≤ n → (remaining n a = 0 ↔ a = n)) := by
  refine ⟨by decide, ?_⟩
  unfold remaining; omega

end Talmud.KilnsAndShardsInTheCourtyard
