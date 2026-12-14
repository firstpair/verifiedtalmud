import VerifiedTalmud.Catalog
/-! 39a:16–17. Count the accustomed day and the new day. Both are forbidden in Rav Pappa’s resolution. Rav Pappa’s question separates fixing a cycle from being concerned for a date. A fixed cycle is always of concern. -/
namespace Talmud.CycleShiftFifteenTwenty
open Catalog

def paragraph16 : List String := ["אמר", "רב", "פפא", "אמריתא", "לשמעתא", "קמיה", "רב", "יהודה", "מדסקרתא", "מקבע", "לא", "קבעה", "מיחש", "מהו", "דניחוש", "לה"]
def paragraph17 : List String := ["אישתיק", "ולא", "א\"ל", "ולא", "מידי", "אמר", "רב", "פפא", "נחזי", "אנן", "היתה", "למודה", "להיות", "רואה", "ליום", "ט\"ו", "ושינתה", "ליום", "כ'", "זה", "וזה", "אסורין"]

def words : List String := paragraph16 ++ paragraph17


def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (old new : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 26).take 12 = ["היתה", "למודה", "להיות", "רואה", "ליום", "ט\"ו", "ושינתה", "ליום", "כ'", "זה", "וזה", "אסורין"]) ∧
    (old = 15 → new = 20 → new - old = 5 ∧ old ≠ new) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (fixed concern : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 7 = ["מקבע", "לא", "קבעה", "מיחש", "מהו", "דניחוש", "לה"]) ∧
    ((fixed = true → concern = true) → concern = false → fixed = false) := by
  refine ⟨by decide, ?_⟩
  cases fixed <;> cases concern <;> decide

end Talmud.CycleShiftFifteenTwenty
