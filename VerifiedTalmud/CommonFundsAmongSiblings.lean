import VerifiedTalmud.Catalog
/-! 139a:5, 139a:6, 139a:7, 139a:9–10. Take two daughters and an even estate. After equal partition, charging personal costs to their own shares leaves the sister’s half unchanged. Apply Rav Yehuda’s distinction for the parallel wording about brothers. Match an earlier draw on the undivided estate, excluding a personal provision made by the living father. Model only the daughters’ maintenance obligation under their mother’s marriage contract. It falls on property inherited by sons. Compare management of the family’s affairs with no such service. Personal dignity alone cannot avoid the charge. Count management as zero or one. -/
namespace Talmud.CommonFundsAmongSiblings
open Catalog

def paragraph5 : List String := ["הניח", "בנות", "גדולות", "וקטנות", "אין", "הגדולות", "מתפרנסות", "על", "ידי", "הקטנות", "ולא", "הקטנות", "נזונות", "על", "הגדולות", "אלא", "חולקות", "בשוה"]
def paragraph6 : List String := ["נשאו", "גדולות", "ישאו", "קטנות", "ואם", "אמרו", "קטנות", "הרי", "אנו", "נושאות", "כדרך", "שנשאתם", "אתם", "אין", "שומעין", "להן"]
def paragraph7 : List String := ["זה", "חומר", "בבנות", "מבבנים", "שהבנות", "נזונות", "על", "הבנים", "ואין", "נזונות", "על", "הבנות:"]
def paragraph9 : List String := ["והא", "אנן", "תנן", "אין", "הגדולים", "מתפרנסין", "על", "הקטנים", "מתני'", "בשרכא"]
def paragraph10 : List String := ["שרכא", "פשיטא", "מהו", "דתימא", "ניחא", "להו", "דלא", "נינוול", "קמ\"ל:"]
def context139ap8 : List String := ["גמ׳", "אמר", "רבא", "האי", "גדול", "אחי", "דלבש", "ואיכסי", "מביתא", "מאי", "דעבד", "עבד"]
def context139ap12 : List String := ["אמר", "רב", "יהודה", "הכי", "קאמר", "נשאו", "גדולים", "לאחר", "מיתת", "אביהן", "ישאו", "קטנים", "לאחר", "מיתת", "אביהן", "אבל", "נשאו", "גדולים", "בחיי", "אביהן", "ואמרו", "קטנים", "לאחר", "מיתת", "אביהן", "הרי", "אנו", "נושאין", "כדרך", "שנשאתם", "אתם", "אין", "שומעין", "להן", "אלא", "מה", "שנתן", "להן", "אביהן", "נתן:"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph9 ++ paragraph10

def recharge (managed amount : Nat) := if managed = 0 then amount else 0
def equalize (afterDeath : Bool) (paid : Nat) := if afterDeath then paid else 0
def maintenance (brothersInherit : Bool) := brothersInherit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context139ap8.drop 1).take 2 = ["אמר", "רבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context139ap12.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem partition (spent half : Nat) :
    ((words.drop 4).take 6 = ["אין", "הגדולות", "מתפרנסות", "על", "ידי", "הקטנות"] ∧
     (words.drop 15).take 3 = ["אלא", "חולקות", "בשוה"]) ∧
    (spent ≤ half → (half-spent)+half+spent = 2*half) := by
  refine ⟨by decide, ?_⟩
  omega

theorem marriage (cost : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 4 = ["נשאו", "גדולות", "ישאו", "קטנות"] ∧
     (words.drop 31).take 3 = ["אין", "שומעין", "להן"]) ∧
    (equalize true cost - equalize false cost = cost) := by
  refine ⟨by decide, ?_⟩
  simp [equalize]

theorem support (inheritedBySons : Bool) :
    ((words.drop 38).take 8 = ["שהבנות", "נזונות", "על", "הבנים", "ואין", "נזונות", "על", "הבנות:"]) ∧
    (maintenance false = false ∧ (maintenance inheritedBySons = true ↔ inheritedBySons = true)) := by
  refine ⟨by decide, ?_⟩
  cases inheritedBySons <;> decide

theorem eldest (cost : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 54).take 2 = ["מתני'", "בשרכא"] ∧
     (words.drop 60).take 5 = ["ניחא", "להו", "דלא", "נינוול", "קמ\"ל:"]) ∧
    (recharge 0 cost = cost ∧ recharge 1 cost = 0 ∧ (recharge 1 cost ≠ recharge 0 cost ↔ 0 < cost)) := by
  refine ⟨by decide, ?_⟩
  simp [recharge] <;> omega

end Talmud.CommonFundsAmongSiblings
