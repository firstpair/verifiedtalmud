import VerifiedTalmud.Catalog
/-! 67b:5–6, 67b:7–8, 67b:12, 67b:13–14, 67b:15. At a single height precisely half the six count. For the split described, only the two birds of the unspecified pair can be assigned with certainty. Count guaranteed fitness alone. Test the proposed reading of Rabbi Yehoshua. Adding a previously uncounted specified bird to the guaranteed pair would exceed the stated two. The distinction of credit from misuse follows later. For the initial unspecified vow one upper application is missing. With uncertainty about two species a bird of each is needed. Use stage zero for this case. Stage one adds a pair to cover the specification. Compare the three and four birds with the one and two of the previous stage. Model the three enumerated stages by a basic replacement and two additional birds for each further commitment. At the second increment the number above the line is five. -/
namespace Talmud.ThreePairsAndSuccessiveVows
open Catalog

def paragraph5 : List String := ["ת\"ש", "חטאת", "ועולה", "וסתומה", "ומפורשת"]
def paragraph6 : List String := ["עשה", "כולן", "למעלה", "מחצה", "כשר", "ומחצה", "פסול", "כולן", "למטה", "מחצה", "כשר", "ומחצה", "פסול", "חציין", "למעלה", "וחציין", "למטה", "אינה", "כשירה", "אלא", "סתומה", "ומתחלקת", "ביניהן"]
def paragraph7 : List String := ["ואילו", "מפורשין", "לא", "ואמאי", "נהי", "נמי", "דעולה", "קרבה", "למטה", "תימשוך", "ותיהוי", "חטאת", "העוף"]
def paragraph8 : List String := ["וכי", "תימא", "הא", "דלא", "כר'", "יהושע", "ומי", "מצית", "אמרת", "הכי"]
def paragraph12 : List String := ["ממין", "א'", "ומשני", "מינין", "תביא", "שתים"]
def paragraph13 : List String := ["פרשה", "נדרה", "[צריכה]", "להביא", "עוד", "ג'", "פרידין"]
def paragraph14 : List String := ["ממין", "אחד", "ומב'", "מינין", "תביא", "ד'"]
def paragraph15 : List String := ["קבעה", "נדרה"]
def context67bp8 : List String := ["וכי", "תימא", "הא", "דלא", "כר'", "יהושע", "ומי", "מצית", "אמרת", "הכי"]
def context67bp10 : List String := ["נתנתן", "לכהן", "הכהן", "צריך", "לעשותן", "שלש", "למעלה", "ואחת", "למטה"]
def context67bp11 : List String := ["לא", "עשה", "כן", "אלא", "עשה", "שתים", "למעלה", "וב'", "למטה", "ולא", "נמלך", "צריכה", "שתביא", "עוד", "פרידה", "אחת", "ותקריבנה", "למעלה"]
def context68ap1 : List String := ["צריכה", "שתביא", "עוד", "חמש", "פרידין", "למעלה"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

def extra (stage : Nat) (mixed : Bool) := 2 * stage + (if mixed then 2 else 1)
def guaranteed (split : Bool) : Nat := if split then 2 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context67bp8.drop 5).take 1 = ["יהושע"]) else
  false

theorem whatIsCertain (s : Bool) :
    ((words.drop 1).take 4 = ["חטאת", "ועולה", "וסתומה", "ומפורשת"] ∧
     (words.drop 8).take 4 = ["מחצה", "כשר", "ומחצה", "פסול"] ∧
     (words.drop 22).take 4 = ["אינה", "כשירה", "אלא", "סתומה"]) ∧
    (guaranteed s + (if s then 1 else 0) = 3 ∧ (guaranteed s = 2 ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem proposedConversion (credit : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 37).take 4 = ["תימשוך", "ותיהוי", "חטאת", "העוף"] ∧
     (words.drop 41).take 6 = ["וכי", "תימא", "הא", "דלא", "כר'", "יהושע"]) ∧
    (guaranteed true < guaranteed true + (if credit then 1 else 0) ↔ credit = true) := by
  refine ⟨by decide, ?_⟩
  cases credit <;> decide

theorem twoSpecies (m : Bool) :
    ((context67bp10.drop 5).take 4 = ["שלש", "למעלה", "ואחת", "למטה"] ∧
     (context67bp11.drop 11).take 5 = ["צריכה", "שתביא", "עוד", "פרידה", "אחת"] ∧
     (words.drop 53).take 4 = ["ומשני", "מינין", "תביא", "שתים"]) ∧
    ((extra 0 m = 2 ↔ m = true) ∧ (extra 0 m = 1 ↔ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem specifiedSpecies (m : Bool) :
    ((words.drop 57).take 2 = ["פרשה", "נדרה"] ∧
     (words.drop 66).take 4 = ["ומב'", "מינין", "תביא", "ד'"]) ∧
    (extra 1 m = extra 0 m + 2 ∧ (extra 1 m = 4 ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem fixedTogether (n : Nat) :
    ((context68ap1.drop 2).take 4 = ["עוד", "חמש", "פרידין", "למעלה"] ∧
     (words.drop 70).take 2 = ["קבעה", "נדרה"]) ∧
    (extra n false = 5 ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  simp [extra] <;> omega

end Talmud.ThreePairsAndSuccessiveVows
