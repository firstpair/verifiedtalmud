import VerifiedTalmud.Catalog
/-! 77a:17–19. The flags record that the blood and the flesh are available. Rabbi Yehoshua’s position is represented by the verse he cites, read as tying the blood to the flesh. -/
namespace Talmud.BloodWithoutFlesh
open Catalog

def paragraph17 : List String := ["רבי", "אליעזר", "אומר", "דם", "אף", "על", "פי", "שאין", "בשר", "שנאמר", "(דברים", "יב,", "כז)", "ודם", "זבחיך", "ישפך", "ומה", "אני", "מקיים", "ועשית", "עולותיך", "הבשר", "והדם", "לומר", "לך", "מה", "דם", "בזריקה", "אף", "בשר", "בזריקה"]
def paragraph18 : List String := ["הוי", "אומר", "לול", "קטן", "יש", "בין", "כבש", "למזבח"]
def paragraph19 : List String := ["ורבי", "יהושע", "נמי", "הכתיב", "ודם", "זבחיך", "ישפך", "אמר", "לך", "הא", "כתיב", "גביה", "והבשר", "תאכל"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev eliezerValid (blood _flesh : Bool) := blood
abbrev yehoshuaValid (blood flesh : Bool) := blood && flesh

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 3 = ["רבי", "אליעזר", "אומר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 39).take 2 = ["ורבי", "יהושע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 3).take 6 = ["דם", "אף", "על", "פי", "שאין", "בשר"]) ∧
    (eliezerValid true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 51).take 2 = ["והבשר", "תאכל"]) ∧
    (eliezerValid b f ≠ yehoshuaValid b f ↔ b = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

end Talmud.BloodWithoutFlesh
