import VerifiedTalmud.Catalog
/-! 107b:20–22. The flags mark a standing Temple and a first consecration that sanctified the place for all time. Rabbi Yehoshua heard that one sacrifices even without a Temple, because the first consecration endures. With the same flags: if Rabbi Eliezer, who required curtains while the Temple was rebuilt, holds that the consecration did not endure, then without a Temple nothing may be offered. -/
namespace Talmud.FirstSanctificationForItsTimeAndForever
open Catalog

def paragraph20 : List String := ["נימא", "דבפלוגתא", "דר\"א", "ור'", "יהושע", "קמיפלגי", "דתנן", "א\"ר", "אליעזר", "כשהיו", "בונין", "בהיכל", "היו", "עושים", "קלעים", "בהיכל", "קלעים", "בעזרות", "אלא", "שבהיכל", "בונין", "מבחוץ", "ובעזרה", "בונין", "מבפנים"]
def paragraph21 : List String := ["א\"ר", "יהושע", "שמעתי", "שהיו", "מקריבין", "אע\"פ", "שאין", "בית", "ואוכלים", "קדשי", "קדשים", "אע\"פ", "שאין", "קלעים", "קדשים", "קלים", "ומעשר", "שני", "אע\"פ", "שאין", "חומה", "מפני", "שקדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא"]
def paragraph22 : List String := ["לאו", "מכלל", "דר\"א", "סבר", "לא", "קידשה"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev mayOffer (templeStanding sanctifiedForever : Bool) := templeStanding || sanctifiedForever

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 2 = ["א\"ר", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 25).take 2 = ["א\"ר", "יהושע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 46).take 8 = ["מפני", "שקדושה", "ראשונה", "קידשה", "לשעתה", "וקידשה", "לעתיד", "לבא"]) ∧
    (mayOffer false true = true ∧ mayOffer true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 54).take 6 = ["לאו", "מכלל", "דר\"א", "סבר", "לא", "קידשה"]) ∧
    (mayOffer false false = false ∧ mayOffer true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FirstSanctificationForItsTimeAndForever
