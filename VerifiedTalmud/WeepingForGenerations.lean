import VerifiedTalmud.Catalog
/-! 35a:11. On the eve of the Ninth of Av, the eighth; the next day is the Ninth. Rabba, who reports it, is not linked: “Rabba said Rabbi Yoḥanan said” may be Rabba bar bar Ḥana. The flags mark weeping for nothing and its being on that day. Because they wept for nothing on that day, God fixed weeping on it for all generations. -/
namespace Talmud.WeepingForGenerations
open Catalog

def words : List String := ["(במדבר", "יד,", "א)", "ותשא", "כל", "העדה", "ויתנו", "את", "קולם", "ויבכו", "אמר", "רבה", "אמר", "רבי", "יוחנן", "אותו", "היום", "[ערב]", "תשעה", "באב", "היה", "אמר", "הקב\"ה", "הן", "בכו", "בכיה", "של", "חנם", "ואני", "אקבע", "להם", "בכיה", "לדורות"]

abbrev dayOf (eve : Nat) : Nat := eve + 1
abbrev weepingFixed (inVain thatDay : Bool) : Bool := inVain && thatDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (e : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 6 = ["אותו", "היום", "[ערב]", "תשעה", "באב", "היה"]) ∧
    (e = 8 → dayOf e = 9) := by
  refine ⟨by decide, ?_⟩
  unfold dayOf
  omega

theorem consequence (v d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 5 = ["הן", "בכו", "בכיה", "של", "חנם"]) ∧
    (weepingFixed v d = true ↔ v = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases d <;> decide

end Talmud.WeepingForGenerations
