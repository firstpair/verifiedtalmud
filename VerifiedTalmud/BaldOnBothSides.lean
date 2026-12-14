import VerifiedTalmud.Catalog
/-! 132a:3–4. A true flag selects Rabbi Eliezer, who leaves her the marriage contract. The Sages leave her the gift. The flags record whether she can still collect under the marriage contract and under the gift. The reported case concerns his sister’s daughter. -/
namespace Talmud.BaldOnBothSides
open Catalog

def paragraph3 : List String := ["כתב", "כל", "נכסיו", "לאשתו", "ויצא", "עליו", "שטר", "חוב", "רבי", "אליעזר", "אומר", "תקרע", "מתנתה", "ותעמוד", "על", "כתובתה", "וחכ\"א", "תקרע", "כתובתה", "ותעמוד", "על", "מתנתה", "ונמצאת", "קרחת", "מכאן", "ומכאן"]
def paragraph4 : List String := ["ואמר", "רבי", "יהודה", "הנחתום", "מעשה", "ואירע", "הדבר", "בבת", "אחותי", "כלה", "ובא", "מעשה", "לפני", "חכמים", "ואמרו", "תקרע", "כתובתה", "ותעמוד", "על", "מתנתה", "ונמצאת", "קרחת", "מכאן", "ומכאן"]

def words : List String := paragraph3 ++ paragraph4
abbrev keepsKetubah (eliezer : Bool) := eliezer
abbrev collects (ketubah gift : Bool) := ketubah || gift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 3 = ["רבי", "אליעזר", "אומר"]) else
  if p = «rebbi-jehudah-the-baker» then decide ((words.drop 28).take 2 = ["יהודה", "הנחתום"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rebbi-jehudah-the-baker» = true ∧
     (words.drop 11).take 5 = ["תקרע", "מתנתה", "ותעמוד", "על", "כתובתה"] ∧
     (words.drop 17).take 5 = ["תקרע", "כתובתה", "ותעמוד", "על", "מתנתה"]) ∧
    (keepsKetubah a ≠ keepsKetubah b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (k g : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rebbi-jehudah-the-baker» = true ∧
     (words.drop 22).take 4 = ["ונמצאת", "קרחת", "מכאן", "ומכאן"]) ∧
    (collects k g = false ↔ k = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases g <;> decide

end Talmud.BaldOnBothSides
