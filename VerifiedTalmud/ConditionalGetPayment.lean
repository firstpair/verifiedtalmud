import VerifiedTalmud.Catalog
/-! 74a:6–8. The flags record that she gave the sum and that she gave it within thirty days. The flags record handing over the cloak itself or its value. This follows the ruling of the Sages reported by Rabban Shimon ben Gamliel. -/
namespace Talmud.ConditionalGetPayment
open Catalog

def paragraph6 : List String := ["מתני׳", "הרי", "זה", "גיטך", "ע\"מ", "שתתני", "לי", "מאתים", "זוז", "הרי", "זו", "מגורשת", "ותתן"]
def paragraph7 : List String := ["ע\"מ", "שתתני", "לי", "מיכן", "ועד", "שלשים", "יום", "אם", "נתנה", "לו", "בתוך", "שלשים", "יום", "מגורשת", "ואם", "לאו", "אינה", "מגורשת"]
def paragraph8 : List String := ["אמר", "רבן", "שמעון", "בן", "גמליאל", "מעשה", "בצידן", "באחד", "שאמר", "לאשתו", "ה\"ז", "גיטך", "ע\"מ", "שתתני", "לי", "איצטליתי", "ואבדה", "איצטליתו", "ואמרו", "חכמים", "תתן", "לו", "את", "דמיה:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev divorced (gave inTime : Bool) := gave && inTime
abbrev satisfied (item value : Bool) := item || value

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 33).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (g t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 11 = ["אם", "נתנה", "לו", "בתוך", "שלשים", "יום", "מגורשת", "ואם", "לאו", "אינה", "מגורשת"]) ∧
    (divorced g t = true ↔ g = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases t <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 47).take 8 = ["ואבדה", "איצטליתו", "ואמרו", "חכמים", "תתן", "לו", "את", "דמיה:"]) ∧
    (satisfied false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ConditionalGetPayment
