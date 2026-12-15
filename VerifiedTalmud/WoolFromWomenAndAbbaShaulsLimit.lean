import VerifiedTalmud.Catalog
/-! 119a:18. The flags say the goods are woolen goods in Judea, linen goods in the Galilee, or wine, oil and flour. Women commonly make the first two there, so one may buy them; the last are presumed to be the husband’s. Abba Shaul allows sales of four and five dinars, enough to make a head covering; the model reads “four and five” as an upper limit of five dinars, so any sum of six or more is beyond it. -/
namespace Talmud.WoolFromWomenAndAbbaShaulsLimit
open Catalog

def words : List String := ["אבל", "לוקחין", "מן", "הנשים:", "ת\"ר", "לוקחין", "מן", "הנשים", "כלי", "צמר", "ביהודה", "וכלי", "פשתן", "בגליל", "אבל", "לא", "יינות", "ושמנים", "וסלתות", "ולא", "מן", "העבדים", "ולא", "מן", "התינוקות", "אבא", "שאול", "אומר", "מוכרת", "אשה", "בארבעה", "וחמשה", "דינר", "כדי", "לעשות", "כפה", "לראשה", "וכולן", "שאמרו", "להטמין", "אסור"]

abbrev mayBuyFromWoman (woolInJudea linenInGalilee wineOilFlour : Bool) : Bool := (woolInJudea || linenInGalilee) && !wineOilFlour
abbrev withinAbbaShaul (d : Nat) : Prop := d ≤ 5

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 25).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem textualCase (w l : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 5).take 14 = ["לוקחין", "מן", "הנשים", "כלי", "צמר", "ביהודה", "וכלי", "פשתן", "בגליל", "אבל", "לא", "יינות", "ושמנים", "וסלתות"]) ∧
    (mayBuyFromWoman true l false = true ∧ mayBuyFromWoman w l true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

theorem consequence (d : Nat) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 28).take 5 = ["מוכרת", "אשה", "בארבעה", "וחמשה", "דינר"]) ∧
    (withinAbbaShaul 4 ∧ withinAbbaShaul 5 ∧ ¬ withinAbbaShaul (d + 6)) := by
  refine ⟨by decide, ?_⟩
  unfold withinAbbaShaul
  omega

end Talmud.WoolFromWomenAndAbbaShaulsLimit
