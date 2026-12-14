import VerifiedTalmud.Catalog
/-! 100b:8–9. The flags mark a slave and following Rabbi Meir. He returns the slave as is (“here is yours before you”) rather than paying the value at the time of robbery. He reverses the attributions. Rabbi Meir then makes the robber pay the value at the time of robbery for slaves as for animals. -/
namespace Talmud.RabbaBarAvuhReversesTheSlaves
open Catalog

def paragraph8 : List String := ["והא", "ר\"מ", "איפכא", "שמעינן", "ליה", "דתנן", "גזל", "בהמה", "והזקינה", "עבדים", "והזקינו", "משלם", "כשעת", "הגזילה", "ר\"מ", "אומר", "בעבדים", "אומר", "לו", "הרי", "שלך", "לפניך"]
def paragraph9 : List String := ["הא", "לא", "קשיא", "כדמחליף", "רבה", "בר", "אבוה", "ותני", "רבי", "מאיר", "אומר", "משלם", "כשעת", "הגזילה", "וחכ\"א", "אומר", "לו", "בעבדים", "הרי", "שלך", "לפניך"]

def words : List String := paragraph8 ++ paragraph9
abbrev paysOriginalValue (isSlave followsMeir : Bool) := !(isSlave && followsMeir)
abbrev paysOriginalValueReversed (isSlave followsMeir : Bool) := !(isSlave && !followsMeir)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 30).take 4 = ["רבי", "מאיר", "אומר", "משלם"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 25).take 4 = ["כדמחליף", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 14).take 8 = ["ר\"מ", "אומר", "בעבדים", "אומר", "לו", "הרי", "שלך", "לפניך"]) ∧
    (paysOriginalValue true m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 29).take 7 = ["ותני", "רבי", "מאיר", "אומר", "משלם", "כשעת", "הגזילה"]) ∧
    (paysOriginalValueReversed s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbaBarAvuhReversesTheSlaves
