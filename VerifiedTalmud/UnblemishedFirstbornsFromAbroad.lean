import VerifiedTalmud.Catalog
/-! 8b:3. Rabbi Shimon says that if they came unblemished they are sacrificed; the flags mark coming from abroad, being unblemished and his view. Ravina, who assigns the mishna, is left unnamed because the catalog’s Ravina entries cannot be told apart here. Rabbi Shimon, the Tanna Rabbi Shimon bar Yoḥai; anyone the model marks as its source is he. -/
namespace Talmud.UnblemishedFirstbornsFromAbroad
open Catalog

def words : List String := ["אמר", "רבינא", "הא", "נמי", "בבכור", "בחוצה", "לארץ", "ורבי", "שמעון", "היא", "דאמר", "אם", "באו", "תמימים", "יקרבו"]

abbrev sacrificed (fromAbroad unblemished shimonView : Bool) : Bool := unblemished && (!fromAbroad || shimonView)
abbrev follows (p : Person) : Bool := decide (p = «shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 5 = ["דאמר", "אם", "באו", "תמימים", "יקרבו"]) ∧
    (sacrificed true true true = true ∧ sacrificed true true false = false ∧ sacrificed a false s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 3 = ["ורבי", "שמעון", "היא"]) ∧
    (∀ p : Person, follows p = true → p = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.UnblemishedFirstbornsFromAbroad
