import VerifiedTalmud.Catalog
/-! 64a:12–14. The flag marks a pattern fixed by three sightings; the number counts the days on which she did not see. A fixed pattern needs three misses to be uprooted, so a single miss leaves it in force. A woman who had seen on the twentieth day and then once on the thirtieth is permitted after missing the twentieth day once: a pattern not fixed three times is uprooted by one miss. Rav Pappa’s own statements in the section are cited by abbreviation; he is linked through “in accordance with Rav Pappa”. -/
namespace Talmud.PappaUprootingAfterOneMiss
open Catalog

def paragraph12 : List String := ["ואינה", "מטהרת", "מן", "הוסת", "וכו'", "א\"ר", "פפא", "לא", "אמרן", "אלא", "דקבעתיה", "תלתא", "זימני", "דצריכי", "תלתא", "זימני", "למעקריה", "אבל", "תרי", "זימני", "בחדא", "זימנא", "מיעקר"]
def paragraph13 : List String := ["מאי", "קמ\"ל", "תנינא", "אין", "האשה", "קובעת", "לה", "וסת", "עד", "שתקבענה", "שלש", "פעמים", "מהו", "דתימא", "חדא", "לחד", "תרי", "לתרתי", "ותלתא", "לתלתא", "קא", "משמע", "לן"]
def paragraph14 : List String := ["תניא", "כותיה", "דרב", "פפא", "היתה", "למודה", "להיות", "רואה", "יום", "עשרים", "ושינתה", "ליום", "שלשים", "זה", "וזה", "אסורין", "הגיע", "יום", "עשרים", "ולא", "ראתה", "מותרת", "לשמש", "עד", "יום", "שלשים", "וחוששת", "ליום", "שלשים"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev uprooted (established : Bool) (misses : Nat) : Bool := decide ((if established then 3 else 1) ≤ misses)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 48).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 13).take 4 = ["דצריכי", "תלתא", "זימני", "למעקריה"]) ∧
    (uprooted e 3 = true ∧ uprooted true 1 = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 62).take 10 = ["הגיע", "יום", "עשרים", "ולא", "ראתה", "מותרת", "לשמש", "עד", "יום", "שלשים"]) ∧
    (uprooted false 1 = true ∧ uprooted e 3 = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PappaUprootingAfterOneMiss
