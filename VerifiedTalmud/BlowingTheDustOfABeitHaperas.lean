import VerifiedTalmud.Catalog
/-! 92b:1–2. The first flag marks one going to offer the Paschal lamb, the second one who comes only to eat teruma; the examination is made for the first and not for the second. The first flag marks blowing the dust before each step, as Rav Yehuda reports from Shmuel; the second a beit haperas trodden flat, which Rav Yehuda bar Abaye reports pure in Rav Yehuda’s name. Rav Yehuda bar Abaye has no catalog entry. -/
namespace Talmud.BlowingTheDustOfABeitHaperas
open Catalog

def paragraph1 : List String := ["שבודקין", "לעושי", "פסח", "ואין", "בודקין", "לאוכלי", "תרומה"]
def paragraph2 : List String := ["מאי", "בודקין", "(לעושי", "פסח)", "אמר", "רב", "יהודה", "אמר", "שמואל", "מנפח", "בית", "הפרס", "והולך", "רב", "יהודה", "בר", "אביי", "משמיה", "דרב", "יהודה", "אמר", "בית", "הפרס", "שנידש", "טהור:"]

def words : List String := paragraph1 ++ paragraph2
abbrev examinedFor (forPesach onlyTeruma : Bool) := forPesach && !onlyTeruma
abbrev passesPure (blewDust trodden : Bool) := blewDust || trodden

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["שבודקין", "לעושי", "פסח", "ואין", "בודקין", "לאוכלי", "תרומה"]) ∧
    (examinedFor true false = true ∧ examinedFor false true = false ∧ examinedFor false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 4 = ["מנפח", "בית", "הפרס", "והולך"]) ∧
    (passesPure true t = true ∧ passesPure b true = true ∧ passesPure false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.BlowingTheDustOfABeitHaperas
