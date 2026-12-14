import VerifiedTalmud.Catalog
/-! 31b:11–12. One should not take it, but if he took it he fulfilled the mitzva; the flags mark idolatry and a lulav that must be burned. It is the asheira of Moses’ time, which must be burned, so its size is considered crushed. -/
namespace Talmud.LulavOfTheAsheiraOfMoses
open Catalog

def paragraph11 : List String := ["של", "אשרה", "ושל", "עיר", "הנדחת:", "ושל", "אשרה", "פסול", "והאמר", "רבא", "לולב", "של", "ע\"ז", "לא", "יטול", "ואם", "נטל", "כשר"]
def paragraph12 : List String := ["הכא", "באשרה", "דמשה", "עסקינן", "דכתותי", "מיכתת", "שיעוריה"]

def words : List String := paragraph11 ++ paragraph12
abbrev fitLulav (idolatry burnedByDecree : Bool) : Bool := !burnedByDecree

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 2 = ["והאמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["לא", "יטול", "ואם", "נטל", "כשר"]) ∧
    (fitLulav true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["דכתותי", "מיכתת", "שיעוריה"]) ∧
    (fitLulav i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.LulavOfTheAsheiraOfMoses
