import VerifiedTalmud.Catalog
/-! 60b:6. In Rabbi Shimon ben Yoḥai’s reading invoking Pinchas, representing the third birthday by its actual day avoids assuming a uniform year. The day of that birthday is included. Exactly one day count passes the stated age test while its successor fails it. This models that test alone. -/
namespace Talmud.PinchasAgeCutoff
open Catalog

def words : List String := ["תניא", "ר'", "שמעון", "בן", "יוחי", "אומר", "גיורת", "פחותה", "מבת", "שלש", "שנים", "ויום", "אחד", "כשירה", "לכהונה", "שנאמר", "(במדבר", "לא,", "יח)", "וכל", "הטף", "בנשים", "אשר", "לא", "ידעו", "משכב", "זכר", "החיו", "לכם", "והרי", "פנחס", "עמהם"]

def below (thirdBirthday elapsed : Nat) := elapsed < thirdBirthday + 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "יוחי"]) else
  if p = «pinchas» then decide ((words.drop 30).take 1 = ["פנחס"]) else
  false

theorem textualCase (d t : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 6).take 9 = ["גיורת", "פחותה", "מבת", "שלש", "שנים", "ויום", "אחד", "כשירה", "לכהונה"] ∧
     (words.drop 29).take 3 = ["והרי", "פנחס", "עמהם"]) ∧
    (below d t ↔ t ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold below
  omega

theorem consequence (d t : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 7).take 6 = ["פחותה", "מבת", "שלש", "שנים", "ויום", "אחד"] ∧
     (words.drop 29).take 3 = ["והרי", "פנחס", "עמהם"]) ∧
    ((below d t ∧ ¬ below d (t+1)) ↔ t = d) := by
  refine ⟨by decide, ?_⟩
  unfold below
  omega

end Talmud.PinchasAgeCutoff
