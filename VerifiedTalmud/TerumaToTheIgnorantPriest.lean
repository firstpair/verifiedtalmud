import VerifiedTalmud.Catalog
/-! 90b:6. The flags mark that one gives teruma and that the priest is an am ha’aretz. Rabbi Yoḥanan says one even causes his death, from “and die therefore if they profane it”. The flags mark that the priest eats in impurity and that the food is sacred. Then he bears the iniquity of guilt. Rabbi Eliezer ben Yaakov is left unnamed because the catalog’s two entries for him are not yet told apart. -/
namespace Talmud.TerumaToTheIgnorantPriest
open Catalog

def words : List String := ["ר'", "יוחנן", "אמר", "אף", "גורם", "לו", "מיתה", "שנאמר", "(ויקרא", "כב,", "ט)", "ומתו", "בו", "כי", "יחללוהו", "דבי", "ר\"א", "בן", "יעקב", "תנא", "אף", "משיאו", "עון", "אשמה", "שנאמר", "(ויקרא", "כב,", "טז)", "והשיאו", "אותם", "עון", "אשמה", "באכלם", "את", "קדשיהם"]

abbrev causesDeath (givesTeruma priestIgnorant : Bool) : Bool := givesTeruma && priestIgnorant
abbrev bringsGuilt (eatsImpure sacredFood : Bool) : Bool := eatsImpure && sacredFood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (g i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["אף", "גורם", "לו", "מיתה"]) ∧
    (causesDeath g i = true ↔ g = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases i <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["אף", "משיאו", "עון", "אשמה"]) ∧
    (bringsGuilt e s = true ↔ e = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.TerumaToTheIgnorantPriest
