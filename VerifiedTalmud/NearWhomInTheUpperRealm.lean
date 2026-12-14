import VerifiedTalmud.Catalog
/-! 85b:8. The numbers are places in the chain told to Rabbi Zeira: Rabbi Yosei son of Rabbi Ḥanina at 0, Rabbi Yoḥanan 1, Rabbi Yannai 2, Rabbi Ḥanina 3, Rabbi Ḥiyya 4. Each is placed next to the following one. No: who would bring the son of the smith (Rabbi Yoḥanan) into the place of flames where Rabbi Ḥiyya sits? Next to Rabbi Yoḥanan is only the following place. -/
namespace Talmud.NearWhomInTheUpperRealm
open Catalog

def words : List String := ["אמר", "ר'", "זירא", "אמש", "נראה", "לי", "ר'", "יוסי", "בר'", "חנינא", "אמרתי", "לו", "אצל", "מי", "אתה", "תקוע", "אמר", "לי", "אצל", "ר'", "יוחנן", "ור'", "יוחנן", "אצל", "מי", "אצל", "ר'", "ינאי", "ור'", "ינאי", "אצל", "מי", "אצל", "ר'", "חנינא", "ור'", "חנינא", "אצל", "מי", "אצל", "ר'", "חייא", "אמרתי", "לו", "ור'", "יוחנן", "אצל", "ר'", "חייא", "לא", "אמר", "לי", "באתר", "דזקוקין", "דנורא", "ובעורין", "דאשא", "מאן", "מעייל", "בר", "נפחא", "לתמן"]

abbrev near (a b : Nat) : Bool := b == a + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 1 = ["יוחנן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 27).take 1 = ["ינאי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 9).take 1 = ["חנינא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 41).take 1 = ["חייא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 4 = ["אצל", "מי", "אתה", "תקוע"]) ∧
    (near 0 1 = true ∧ near 1 2 = true ∧ near 2 3 = true ∧ near 3 4 = true ∧ near n (n + 1) = true) := by
  refine ⟨by decide, ?_⟩
  simp [near]

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 57).take 5 = ["מאן", "מעייל", "בר", "נפחא", "לתמן"]) ∧
    (near 1 4 = false ∧ (near 1 n = true → n = 2)) := by
  refine ⟨by decide, ?_⟩
  simp [near] <;> omega

end Talmud.NearWhomInTheUpperRealm
