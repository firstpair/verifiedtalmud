import VerifiedTalmud.Catalog
/-! 12a:2–4. The first flag marks that the vow refers to the offering itself, the second that it refers to a prohibition such as notar. Rav Huna son of Rav Natan places the mishna’s notar in a burnt offering, and associating with the offering binds. One might think he meant the prohibition of notar, which would be associating with a forbidden item and would not bind. The mishna teaches that he means the offering. -/
namespace Talmud.NotarOfABurntOffering
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "נתן", "בנותר", "של", "עולה", "אמר", "ליה", "אם", "כן", "ליתני", "בבשר", "עולה"]
def paragraph3 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "בשר", "עולה", "דאסור", "דהא", "בקרבן", "קא", "מתפיס", "נותר", "ופיגול", "דעולה", "איצטריכא"]
def paragraph4 : List String := ["סלקא", "דעתך", "אמינא", "כאיסור", "נותר", "כאיסור", "פיגול", "והוה", "ליה", "כמתפיס", "בדבר", "האסור", "ולא", "מיתסר", "קא", "משמע", "לן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev binds (meansOffering meansProhibition : Bool) := meansOffering || !meansProhibition

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 2).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 20).take 5 = ["לא", "מיבעיא", "בשר", "עולה", "דאסור"]) ∧
    (binds true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 40).take 7 = ["והוה", "ליה", "כמתפיס", "בדבר", "האסור", "ולא", "מיתסר"]) ∧
    (binds false true = false ∧ binds true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotarOfABurntOffering
