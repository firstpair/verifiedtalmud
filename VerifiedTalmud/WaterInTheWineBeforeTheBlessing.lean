import VerifiedTalmud.Catalog
/-! 50a:18–19. The flags mark that they eat in one house and that some of them see each other. Then they join. The flags mark that we follow Rabbi Eliezer and that water was added. He withholds the blessing until water is added; the Rabbis bless in any case. -/
namespace Talmud.WaterInTheWineBeforeTheBlessing
open Catalog

def paragraph18 : List String := ["שתי", "חבורות", "שהיו", "אוכלות", "בבית", "אחד", "בזמן", "שמקצתן", "רואין", "אלו", "את", "אלו", "הרי", "אלו", "מצטרפין", "לזמון", "ואם", "לאו", "אלו", "מזמנין", "לעצמן", "ואלו", "מזמנין", "לעצמן"]
def paragraph19 : List String := ["אין", "מברכין", "על", "היין", "עד", "שיתן", "לתוכו", "מים", "דברי", "ר'", "אליעזר", "וחכ\"א", "מברכין:"]

def words : List String := paragraph18 ++ paragraph19
abbrev joinForZimmun (sameHouse seeEachOther : Bool) : Bool := sameHouse && seeEachOther
abbrev blessWine (eliezerView watered : Bool) : Bool := !eliezerView || watered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 34).take 1 = ["אליעזר"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 4 = ["הרי", "אלו", "מצטרפין", "לזמון"]) ∧
    (joinForZimmun h s = true ↔ h = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (e w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 8 = ["אין", "מברכין", "על", "היין", "עד", "שיתן", "לתוכו", "מים"]) ∧
    (blessWine e w = false ↔ e = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.WaterInTheWineBeforeTheBlessing
