import VerifiedTalmud.Catalog
/-! 9b:3–4. The flags mark idol worship, forbidden relations and bloodshed; all three were present. The number counts rulers. The bed cannot hold two counterparts ruling together, God and the idol. Rabbi Yonatan here is the Amora quoted by Rabbi Shmuel bar Naḥmani. -/
namespace Talmud.StretchingBedTooShortForTwo
open Catalog

def paragraph3 : List String := ["מקדש", "ראשון", "מפני", "מה", "חרב", "מפני", "ג'", "דברים", "שהיו", "בו", "ע\"ז", "וגלוי", "עריות", "ושפיכות", "דמים", "ע\"ז", "דכתיב", "(ישעיהו", "כח,", "כ)", "כי", "קצר", "המצע", "מהשתרע"]
def paragraph4 : List String := ["מאי", "קצר", "המצע", "מהשתרע", "א\"ר", "יונתן", "קצר", "מצע", "זה", "מהשתרר", "עליו", "שני", "רעים", "כאחד"]

def words : List String := paragraph3 ++ paragraph4
abbrev causes (idolatry immorality bloodshed : Bool) : Nat := (if idolatry then 1 else 0) + (if immorality then 1 else 0) + (if bloodshed then 1 else 0)
abbrev bedHolds (rulers : Nat) : Bool := decide (rulers ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 28).take 2 = ["א\"ר", "יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 11).take 4 = ["וגלוי", "עריות", "ושפיכות", "דמים"]) ∧
    (causes true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 30).take 8 = ["קצר", "מצע", "זה", "מהשתרר", "עליו", "שני", "רעים", "כאחד"]) ∧
    (bedHolds 2 = false ∧ bedHolds 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StretchingBedTooShortForTwo
