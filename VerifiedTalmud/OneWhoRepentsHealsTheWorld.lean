import VerifiedTalmud.Catalog
/-! 86b:7. Rabbi Meir (ר״מ) says that for one individual who repents the whole world is forgiven; a world of 100 stands for any size. Hosea 14:5 says “from him”, singular, not “from them”. -/
namespace Talmud.OneWhoRepentsHealsTheWorld
open Catalog

def words : List String := ["תניא", "היה", "ר\"מ", "אומר", "גדולה", "תשובה", "שבשביל", "יחיד", "שעשה", "תשובה", "מוחלין", "לכל", "העולם", "כולו", "שנא'", "ארפא", "משובתם", "אוהבם", "נדבה", "כי", "שב", "אפי", "ממנו", "מהם", "לא", "נאמר", "אלא", "ממנו"]

abbrev forgivenCount (worldSize : Nat) (oneRepents : Bool) : Nat := if oneRepents then worldSize else 0
abbrev pronounCount (fromHim : Bool) : Nat := if fromHim then 1 else 2
abbrev sage : Person := «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 6 = ["גדולה", "תשובה", "שבשביל", "יחיד", "שעשה", "תשובה"]) ∧
    (sage = «rabbi-meir» ∧ forgivenCount 100 true = 100 ∧ forgivenCount 100 false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 5 = ["מהם", "לא", "נאמר", "אלא", "ממנו"]) ∧
    (pronounCount true = 1 ∧ pronounCount false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneWhoRepentsHealsTheWorld
