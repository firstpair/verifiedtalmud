import VerifiedTalmud.Catalog
/-! 22a:12–14. The flags mark that a rock layer separates the roots inside and outside Eretz Yisrael, and that the roots intertwine. Rabban Shimon ben Gamliel’s reason is the dividing rock, so each part follows its own land. Rabbi (Rabbi Yehuda HaNasi) reasons that the roots turn back and intertwine, so even with a rock the parts are not kept apart. -/
namespace Talmud.RootsAcrossTheBorder
open Catalog

def paragraph12 : List String := ["לא", "מקצת", "שרשין", "בארץ", "ומקצת", "שרשין", "בחוצה", "לארץ", "ומאי", "טעמא", "דרשב\"ג", "דמפסיק", "צונמא"]
def paragraph13 : List String := ["מאי", "טעמא", "דרבי", "דהדרי", "ערבי"]
def paragraph14 : List String := ["במאי", "קמיפלגי", "מר", "סבר", "אוירא", "מבלבל", "ומ\"ס", "האי", "לחודיה", "קאי", "והאי", "לחודיה", "קאי:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev separateStatus (rockDivides rootsIntertwine : Bool) : Bool := rockDivides && !rootsIntertwine

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 15).take 1 = ["דרבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 2 = ["דמפסיק", "צונמא"]) ∧
    (separateStatus true false = true ∧ separateStatus false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 16).take 2 = ["דהדרי", "ערבי"]) ∧
    (separateStatus d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RootsAcrossTheBorder
