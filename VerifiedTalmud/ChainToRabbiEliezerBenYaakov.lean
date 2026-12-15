import VerifiedTalmud.Catalog
/-! 43b:19. Rabbi Yitzḥak says in the name of Rabbi Yoḥanan. The number counts named links; Rabbi Yoḥanan cites Rabbi Eliezer ben Yaakov, so two speakers and the origin make three. Rabbi Eliezer ben Yaakov is left unnamed because the catalog cannot yet tell its two entries apart. -/
namespace Talmud.ChainToRabbiEliezerBenYaakov
open Catalog

def words : List String := ["ואמר", "רבי", "יצחק", "אמר", "רבי", "יוחנן", "משום", "רבי", "אליעזר", "בן", "יעקב"]

abbrev transmits (teller source : Person) : Bool := decide (teller = «rabbi-yitzhak») && decide (source = «rabbi-yochanan-b-napacha»)
abbrev chainLength (namesOrigin : Bool) (links : Nat) : Nat := if namesOrigin then links + 1 else links

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["רבי", "יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["ואמר", "רבי", "יצחק", "אמר", "רבי", "יוחנן"]) ∧
    (transmits «rabbi-yitzhak» «rabbi-yochanan-b-napacha» = true ∧ transmits «rabbi-yochanan-b-napacha» «rabbi-yitzhak» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 5 = ["משום", "רבי", "אליעזר", "בן", "יעקב"]) ∧
    (chainLength true n = n + 1) := by
  refine ⟨by decide, ?_⟩
  simp [chainLength]

end Talmud.ChainToRabbiEliezerBenYaakov
