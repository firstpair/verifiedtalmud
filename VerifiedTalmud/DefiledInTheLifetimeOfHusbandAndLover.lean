import VerifiedTalmud.Catalog
/-! 29a:5–6. The first flag marks reading it like the husband and the lover, the second a prohibition during her life. Like them, it forbids teruma during the priest’s life, excluding marriage to a priest after her husband’s death. The first flag marks the comparison to husband and lover, the second Rabbi Akiva’s reading. He rejects the comparison, so the verse can forbid her to a priest after her husband’s death. -/
namespace Talmud.DefiledInTheLifetimeOfHusbandAndLover
open Catalog

def paragraph5 : List String := ["אמר", "לך", "מסתברא", "דומיא", "דבעל", "ובועל", "מה", "בעל", "ובועל", "מחיים", "אף", "תרומה", "נמי", "מחיים", "לאפוקי", "כהונה", "דלאחר", "מיתה"]
def paragraph6 : List String := ["ור\"ע", "דומיא", "דבעל", "ובועל", "לית", "ליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbidsTeruma (likeHusbandAndLover duringLife : Bool) : Bool := !likeHusbandAndLover || duringLife
abbrev forbidsPriesthoodAfterDeath (likeHusbandAndLover : Bool) (akivaReading : Bool) : Bool := akivaReading && !likeHusbandAndLover

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 18).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 6).take 8 = ["מה", "בעל", "ובועל", "מחיים", "אף", "תרומה", "נמי", "מחיים"]) ∧
    (forbidsTeruma true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 5 = ["דומיא", "דבעל", "ובועל", "לית", "ליה"]) ∧
    (forbidsPriesthoodAfterDeath false true = true ∧ forbidsPriesthoodAfterDeath true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DefiledInTheLifetimeOfHusbandAndLover
