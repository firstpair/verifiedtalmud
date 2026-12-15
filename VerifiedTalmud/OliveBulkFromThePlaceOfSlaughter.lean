import VerifiedTalmud.Catalog
/-! 25a:15–17. The first flag marks reading “the place of its slaughter” literally, the second that the animal must be examined before eating. Rabbi Akiva’s “an olive-bulk raw from the place of its slaughter” supports Rav Huna, who needs no examination, only on the literal reading. The flags are as before. Rabbi Ḥiyya taught “the actual place of slaughter”, so the literal reading holds, and Rami bar Abba agrees with Rav Huna exactly when no examination is required. -/
namespace Talmud.OliveBulkFromThePlaceOfSlaughter
open Catalog

def paragraph15 : List String := ["והאנן", "תנן", "מתניתין", "כדרב", "הונא", "דתנן", "ר\"ע", "אומר", "אפילו", "כזית", "חי", "מבית", "טביחתה", "מאי", "לאו", "מבית", "טביחתה", "ממש"]
def paragraph16 : List String := ["לא", "ממקום", "שטובחת", "אכילתה"]
def paragraph17 : List String := ["והא", "תני", "רבי", "חייא", "מקום", "טביחתה", "ממש", "אלא", "רמי", "בר", "אבא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev withHuna (literalPlace needsExamination : Bool) : Bool := literalPlace && !needsExamination

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["כדרב", "הונא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 6).take 1 = ["ר\"ע"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 24).take 2 = ["רבי", "חייא"]) else
  if p = «rami-b-abba» then decide ((words.drop 30).take 3 = ["רמי", "בר", "אבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rami-b-abba» = true ∧
     (words.drop 8).take 5 = ["אפילו", "כזית", "חי", "מבית", "טביחתה"]) ∧
    (withHuna l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rami-b-abba» = true ∧
     (words.drop 22).take 7 = ["והא", "תני", "רבי", "חייא", "מקום", "טביחתה", "ממש"]) ∧
    (withHuna true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OliveBulkFromThePlaceOfSlaughter
