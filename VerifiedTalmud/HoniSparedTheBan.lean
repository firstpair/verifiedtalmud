import VerifiedTalmud.Catalog
/-! 19a:9. The flags mark that the man is Ḥoni and that he acted presumptuously before God. Presumption alone would bring a ban; being Ḥoni prevents it. Ḥoni nags God like a son nagging his father, and his will is done. Whatever his conduct, the ban does not fall on him, while the same conduct by another would bring it. -/
namespace Talmud.HoniSparedTheBan
open Catalog

def words : List String := ["שלח", "לו", "שמעון", "בן", "שטח", "אלמלא", "חוני", "אתה", "גוזרני", "עליך", "נידוי", "אבל", "מה", "אעשה", "לך", "שאתה", "מתחטא", "לפני", "המקום", "ועושה", "לך", "רצונך", "כבן", "שהוא", "מתחטא", "על", "אביו", "ועושה", "לו", "רצונו", "ועליך", "הכתוב", "אומר", "(משלי", "כג,", "כה)", "ישמח", "אביך", "ואמך", "ותגל", "יולדתך:"]

abbrev banned (isHoni presumed : Bool) := presumed && !isHoni

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-shetach» then decide ((words.drop 0).take 5 = ["שלח", "לו", "שמעון", "בן", "שטח"]) else
  if p = «choni-hameagel1» then decide ((words.drop 5).take 3 = ["אלמלא", "חוני", "אתה"]) else
  false

theorem textualCase (h p : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «choni-hameagel1» = true ∧
     (words.drop 5).take 6 = ["אלמלא", "חוני", "אתה", "גוזרני", "עליך", "נידוי"]) ∧
    (banned h p = true ↔ p = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-b-shetach» = true ∧
     inPassage «choni-hameagel1» = true ∧
     (words.drop 11).take 8 = ["אבל", "מה", "אעשה", "לך", "שאתה", "מתחטא", "לפני", "המקום"]) ∧
    (banned true p = false ∧ banned false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HoniSparedTheBan
