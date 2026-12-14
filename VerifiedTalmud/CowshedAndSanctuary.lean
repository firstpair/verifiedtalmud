import VerifiedTalmud.Catalog
/-! 98b:2–4. Rabbi Akiva sets a bridal house at four by six cubits, which Rabbi Yishmael calls a cowshed; the mishna’s small house is six by eight. The numbers are cubits. The dimensions in cubits are those of the mishna: small house six by eight, large house eight by ten, hall ten by ten. Rabban Shimon ben Gamliel compares the proportions with the Sanctuary. -/
namespace Talmud.CowshedAndSanctuary
open Catalog

def paragraph2 : List String := ["מתני׳", "המוכר", "מקום", "לחבירו", "וכן", "המקבל", "מקום", "מחבירו", "לעשות", "לו", "בית", "חתנות", "לבנו", "ובית", "אלמנות", "לבתו", "בונה", "ארבע", "אמות", "על", "שש", "דברי", "ר'", "עקיבא", "רבי", "ישמעאל", "אומר", "רפת", "בקר", "היא", "זו"]
def paragraph3 : List String := ["הרוצה", "לעשות", "רפת", "בקר", "בונה", "ד'", "אמות", "על", "שש"]
def paragraph4 : List String := ["בית", "קטן", "שש", "על", "ח'", "גדול", "ח'", "על", "עשר", "טרקלין", "י'", "על", "י'", "רומו", "כחצי", "ארכו", "וכחצי", "רחבו", "ראיה", "לדבר", "רבן", "שמעון", "בן", "גמליאל", "אומר", "כבנין", "ההיכל:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev area (l w : Nat) : Nat := l * w
abbrev height (l w : Nat) : Nat := l / 2 + w / 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 23).take 1 = ["עקיבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 60).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 5 = ["בונה", "ארבע", "אמות", "על", "שש"]) ∧
    (area 4 6 = 24 ∧ area 4 6 < area 6 8 ∧ area 6 8 < area 8 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 53).take 5 = ["רומו", "כחצי", "ארכו", "וכחצי", "רחבו"]) ∧
    (height 6 8 = 7 ∧ height 8 10 = 9 ∧ height 10 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CowshedAndSanctuary
