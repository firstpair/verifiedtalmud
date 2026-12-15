import VerifiedTalmud.Catalog
/-! 83b:1. Rabbi (Yehuda HaNasi) reads “one day” as a special day that needs an announcement: on those days a seller of an animal must tell the buyer he sold its mother or young for slaughter. The flags mark such a day and such a sale. Four seasons a year, the eves of the festivals when slaughter is common. -/
namespace Talmud.FourSeasonsToTellTheBuyer
open Catalog

def words : List String := ["רבי", "אומר", "יום", "אחד", "יום", "המיוחד", "טעון", "כרוז", "מכאן", "אמרו", "בארבעה", "פרקים", "בשנה", "המוכר", "בהמה", "לחבירו", "צריך", "להודיעו:"]

abbrev mustInform (season sellsMotherOrYoung : Bool) : Bool := season && sellsMotherOrYoung
abbrev seasons : Nat := 4

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 6 = ["יום", "אחד", "יום", "המיוחד", "טעון", "כרוז"]) ∧
    (mustInform true true = true ∧ mustInform false s = false ∧ mustInform d false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 3 = ["בארבעה", "פרקים", "בשנה"]) ∧
    (seasons = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourSeasonsToTellTheBuyer
