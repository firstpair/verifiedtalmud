import VerifiedTalmud.Catalog
/-! 38b:15. Rabbi Yirmeya asks Rabbi Zeira about Rabbi Yoḥanan’s blessing; the flag says the pit was removed, which is what raises the question. The numbers are the olive’s whole volume and its pit; once the pit is taken out less than the olive’s volume is eaten. -/
namespace Talmud.BlessingOverASaltedOliveWithoutItsPit
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "ירמיה", "לרבי", "זירא", "רבי", "יוחנן", "היכי", "מברך", "על", "זית", "מליח", "כיון", "דשקילא", "לגרעיניה"]

abbrev eatenVolume (whole pit : Nat) : Nat := whole - pit
abbrev asks (p : Person) (pitRemoved : Bool) : Bool := p = «rabbi-yirmeyah» && pitRemoved

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["לרבי", "זירא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 10 = ["רבי", "יוחנן", "היכי", "מברך", "על", "זית", "מליח", "כיון", "דשקילא", "לגרעיניה"]) ∧
    (asks «rabbi-yirmeyah» a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w p : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 3 = ["כיון", "דשקילא", "לגרעיניה"]) ∧
    (p > 0 → p ≤ w → eatenVolume w p < w) := by
  refine ⟨by decide, ?_⟩
  unfold eatenVolume
  omega

end Talmud.BlessingOverASaltedOliveWithoutItsPit
