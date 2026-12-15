import VerifiedTalmud.Catalog
/-! 119b:25–26. The first flag marks the great public altar, the second that the offering was brought inside it. This version of Rami bar Hama’s statement applies them at the great altar and not at a small private altar; it is said to disagree with Rabbi Elazar, for whom an offering brought inside is treated as the great altar’s in every respect. The first flag marks a burnt offering of a private altar, the second that it was brought into the area of the great altar. Rabbi Elazar says the partitions absorb it for all matters; Rabbi Zeira’s dilemma about it continues beyond the cited range, so only Rabbi Elazar’s premise is modeled. -/
namespace Talmud.WallsAbsorbThePrivateAltarOffering
open Catalog

def paragraph25 : List String := ["אימא", "נוהגין", "בבמה", "גדולה", "ואין", "נוהגין", "בבמה", "קטנה", "ופליגא", "דרבי", "אלעזר", "דאמר", "רבי", "אלעזר", "עולת", "במת", "יחיד", "שהכניסה", "בפנים", "קלטוה", "מחיצות", "לכל", "דבר"]
def paragraph26 : List String := ["בעי", "רבי", "זירא", "עולת", "במת", "יחיד"]

def words : List String := paragraph25 ++ paragraph26
abbrev ritesApply (greatAltar broughtInside : Bool) := greatAltar || broughtInside
abbrev absorbed (privateAltarOffering broughtInside : Bool) := privateAltarOffering && broughtInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 11).take 3 = ["דאמר", "רבי", "אלעזר"]) else
  if p = «rav-zera» then decide ((words.drop 23).take 3 = ["בעי", "רבי", "זירא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 1).take 7 = ["נוהגין", "בבמה", "גדולה", "ואין", "נוהגין", "בבמה", "קטנה"]) ∧
    (ritesApply true b = true ∧ ritesApply false false = false ∧ ritesApply false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 23).take 6 = ["בעי", "רבי", "זירא", "עולת", "במת", "יחיד"]) ∧
    (absorbed true true = true ∧ absorbed true false = false ∧ absorbed false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WallsAbsorbThePrivateAltarOffering
