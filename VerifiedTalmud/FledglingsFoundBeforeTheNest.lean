import VerifiedTalmud.Catalog
/-! 11a:2. The first flag marks fledglings designated inside the nest, the second that they were found before the nest. Found outside, they are forbidden. The first flag is what the majority indicates, the second what proximity indicates. When they conflict, follow the majority. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.FledglingsFoundBeforeTheNest
open Catalog

def words : List String := ["בתוך", "הקן", "ומצא", "לפני", "הקן", "אסורין:", "לימא", "מסייע", "ליה", "לר'", "חנינא", "דאמר", "ר'", "חנינא", "רוב", "וקרוב", "הלך", "אחר", "הרוב"]

abbrev permittedBird (designatedInNest foundBeforeNest : Bool) : Bool := designatedInNest && !foundBeforeNest
abbrev conclusion (majority near : Bool) : Bool := if majority != near then majority else near

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 9).take 2 = ["לר'", "חנינא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 2).take 3 = ["ומצא", "לפני", "הקן"]) ∧
    (permittedBird true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 14).take 5 = ["רוב", "וקרוב", "הלך", "אחר", "הרוב"]) ∧
    (conclusion true n = true ∧ conclusion false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FledglingsFoundBeforeTheNest
