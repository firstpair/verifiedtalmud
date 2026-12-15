import VerifiedTalmud.Catalog
/-! 92a:1–2. A metal coal in the public domain may be extinguished, but not a wood coal, whose extinguishing is prohibited by Torah law. The first flag is a metal coal; the second that it endangers the public. For an unintentional act Shmuel follows Rabbi Shimon, but for a labor not needed for its own sake he follows Rabbi Yehuda, who holds it prohibited by Torah law. Rabbi Yehuda is the Tanna rabbi-yehudah-b-ilai. The first flag is that the act was intended; the second that it is a labor. -/
namespace Talmud.ShmuelOnTheWoodCoal
open Catalog

def paragraph1 : List String := ["אבל", "לא", "גחלת", "של", "עץ", "ואי", "ס\"ד", "כר\"ש", "ס\"ל", "אפילו", "גחלת", "של", "עץ", "נמי"]
def paragraph2 : List String := ["בדבר", "שאין", "מתכוין", "סבר", "לה", "כר\"ש", "במלאכה", "שאינה", "צריכה", "לגופה", "סבר", "לה", "כרבי", "יהודה"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayExtinguish (metalCoal publicDanger : Bool) : Bool := metalCoal && publicDanger
abbrev torahForbidden (intended labor : Bool) : Bool := intended && labor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["אבל", "לא", "גחלת", "של", "עץ"]) ∧
    (mayExtinguish false d = false ∧ mayExtinguish true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 8 = ["במלאכה", "שאינה", "צריכה", "לגופה", "סבר", "לה", "כרבי", "יהודה"]) ∧
    (torahForbidden false l = false ∧ torahForbidden true true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ShmuelOnTheWoodCoal
