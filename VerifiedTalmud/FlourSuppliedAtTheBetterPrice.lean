import VerifiedTalmud.Catalog
/-! 90b:1–4. Four, since the Temple treasury takes the better rate; quantities are se’a per sela. Still four: the treasury has the upper hand either way. -/
namespace Talmud.FlourSuppliedAtTheBetterPrice
open Catalog

def paragraph1 : List String := ["משלש", "ועמדו", "מארבע", "מספק", "מארבע", "שיד", "הקדש", "על", "העליונה"]
def paragraph2 : List String := ["תניא", "כוותיה", "דרבי", "חייא", "בר", "יוסף", "תניא", "כוותיה", "דרבי", "יוחנן"]
def paragraph3 : List String := ["תניא", "כוותיה", "דרבי", "חייא", "בר", "יוסף", "בירוצי", "מידות", "הללו", "מה", "היו", "עושין", "בהן", "אם", "יש", "זבח", "אחר", "יקריבו", "עמו", "ואם", "לנו", "יפסלו", "בלינה", "ואם", "לאו", "מקיצין", "בהן", "את", "המזבח", "וקיץ", "זה", "מהו", "עולות", "הבשר", "לשם", "ועורות", "לכהנים"]
def paragraph4 : List String := ["תניא", "כוותיה", "דרבי", "יוחנן", "המקבל", "עליו", "לספק", "סלתות", "מארבע", "ועמדו", "משלש", "מספק", "מארבע", "משלש", "ועמדו", "מארבע", "מספק", "מארבע", "שיד", "הקדש", "על", "העליונה", "וזהו", "ששנינו", "מותר", "נסכים", "לקיץ", "המזבח:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev supply (contracted market : Nat) : Nat := max contracted market

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 22).take 4 = ["חייא", "בר", "יוסף", "בירוצי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 59).take 3 = ["יוחנן", "המקבל", "עליו"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["משלש", "ועמדו", "מארבע", "מספק", "מארבע"]) ∧
    (supply 3 4 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 60).take 9 = ["המקבל", "עליו", "לספק", "סלתות", "מארבע", "ועמדו", "משלש", "מספק", "מארבע"]) ∧
    (supply 4 3 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlourSuppliedAtTheBetterPrice
