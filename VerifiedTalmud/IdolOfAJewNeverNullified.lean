import VerifiedTalmud.Catalog
/-! 53a:1–2. The flags mark that a gentile nullifies it and that a Jew has a share in it. A Jew cannot nullify a gentile’s idol, but a gentile can nullify his own. Rabbi Shimon ben Menasya: the idol of a Jew is never nullified. Rabbi Hillel son of Rabbi Valles: this is needed where a gentile has a share, since the Jew worships it on his own account, so the gentile’s nullification does not help. -/
namespace Talmud.IdolOfAJewNeverNullified
open Catalog

def paragraph1 : List String := ["דרבי", "וולס", "לא", "נצרכה", "שיש", "לו", "בה", "שותפות", "וקמ\"ל", "ישראל", "הוא", "דלא", "מבטל", "דעובד", "כוכבים", "אבל", "עובד", "כוכבים", "דנפשיה", "מבטל"]
def paragraph2 : List String := ["איכא", "דמתני", "לה", "אברייתא", "ר\"ש", "בן", "מנסיא", "אומר", "עבודת", "כוכבים", "של", "ישראל", "אין", "לה", "בטילה", "עולמית", "מאי", "עולמית", "א\"ר", "הילל", "בריה", "דר'", "וולס", "לא", "נצרכה", "אלא", "שיש", "לו", "לעובד", "כוכבים", "בה", "שותפות", "וקמ\"ל", "דישראל", "אדעתא", "דנפשיה", "פלח:"]

def words : List String := paragraph1 ++ paragraph2
abbrev nullified (gentileNullifies jewHasShare : Bool) : Bool := gentileNullifies && !jewHasShare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 24).take 3 = ["ר\"ש", "בן", "מנסיא"]) else
  if p = «rabbi-hillel-b-rabbi-valles» then decide ((words.drop 39).take 4 = ["הילל", "בריה", "דר'", "וולס"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 16).take 4 = ["עובד", "כוכבים", "דנפשיה", "מבטל"]) ∧
    (nullified true false = true ∧ nullified false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 53).take 3 = ["דישראל", "אדעתא", "דנפשיה"]) ∧
    (nullified n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.IdolOfAJewNeverNullified
