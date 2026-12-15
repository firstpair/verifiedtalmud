import VerifiedTalmud.Catalog
/-! 28b:6–7. He told them to honor their colleagues, keep their children from higayon, seat them among scholars, and know before Whom they pray: four counsels. The flags are the four counsels. Through these together they merit the World-to-Come. -/
namespace Talmud.RabbiEliezersCounselOnHisSickbed
open Catalog

def paragraph6 : List String := ["ת\"ר", "כשחלה", "ר'", "אליעזר", "נכנסו", "תלמידיו", "לבקרו", "אמרו", "לו", "רבינו", "למדנו", "אורחות", "חיים", "ונזכה", "בהן", "לחיי", "העולם", "הבא"]
def paragraph7 : List String := ["אמר", "להם", "הזהרו", "בכבוד", "חבריכם", "ומנעו", "בניכם", "מן", "ההגיון", "והושיבום", "בין", "ברכי", "תלמידי", "חכמים", "וכשאתם", "מתפללים", "דעו", "לפני", "מי", "אתם", "עומדים", "ובשביל", "כך", "תזכו", "לחיי", "העולם", "הבא"]

def words : List String := paragraph6 ++ paragraph7
abbrev counsels (p : Person) : Nat := if p = «rabbi-eliezer-b-hyrcanus» then 4 else 0
abbrev merits (honor restrain seat know : Bool) : Bool := honor && restrain && seat && know

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 6 = ["כשחלה", "ר'", "אליעזר", "נכנסו", "תלמידיו", "לבקרו"]) ∧
    (counsels «rabbi-eliezer-b-hyrcanus» = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 39).take 6 = ["ובשביל", "כך", "תזכו", "לחיי", "העולם", "הבא"]) ∧
    (merits a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.RabbiEliezersCounselOnHisSickbed
