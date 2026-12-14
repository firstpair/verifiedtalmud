import VerifiedTalmud.Catalog
/-! 51b:7–9. He remains responsible; setting it aside does not discharge him until it is given. Reish Lakish derives it from valuations, Rabbi Yonatan via Rav Dimi from the pilgrim’s burnt offering. The first flag says he set it aside, the second that the priest received it. The mishna’s own verse, “you shall surely redeem”: the duty ends only when the redemption is done. -/
namespace Talmud.ResponsibilityForRedemptionMoney
open Catalog

def paragraph7 : List String := ["המפריש", "פדיון", "בנו", "ואבד", "חייב", "באחריותו:", "מנלן", "א\"ר", "שמעון", "בן", "לקיש", "אתיא", "ערך", "ערך", "מערכין"]
def paragraph8 : List String := ["רב", "דימי", "א\"ר", "יונתן", "(שמות", "לד,", "כ)", "וכל", "בכור", "בניך", "תפדה", "ולא", "יראו", "פני", "ריקם", "ויליף", "ריקם", "ריקם", "מעולת", "ראייה", "מה", "עולת", "ראייה", "חייב", "באחריותו", "אף", "פדיון", "הבן", "חייב", "באחריותו"]
def paragraph9 : List String := ["מתקיף", "לה", "רב", "פפא", "קרא", "לקרא", "אלא", "א\"ר", "פפא", "הא", "כדקתני", "טעמא", "(במדבר", "יח,", "טו)", "יהיה", "לך", "אך", "פדה", "תפדה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev obligationDone (separated givenToPriest : Bool) : Bool := givenToPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 4 = ["א\"ר", "שמעון", "בן", "לקיש"]) else
  if p = «rav-dimi» then decide ((words.drop 15).take 3 = ["רב", "דימי", "א\"ר"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 17).take 2 = ["א\"ר", "יונתן"]) else
  if p = «rav-pappa» then decide ((words.drop 45).take 4 = ["מתקיף", "לה", "רב", "פפא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 5 = ["המפריש", "פדיון", "בנו", "ואבד", "חייב"]) ∧
    (obligationDone s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 51).take 6 = ["אלא", "א\"ר", "פפא", "הא", "כדקתני", "טעמא"]) ∧
    (obligationDone s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ResponsibilityForRedemptionMoney
