import VerifiedTalmud.Catalog
/-! 11b:5. Contrast a night reserved for redemption in Rabbi Yehoshua’s argument with a night protected from harm in Rabbi Eliezer’s reading. Record only what is inferred from this particular verse. Treat the two functions assigned to the phrase as alternatives. Only the reserved-night reading supplies this argument about the month. This does not address other sources for a date. -/
namespace Talmud.TwoReadingsOfTheWatchedNight
open Catalog

def words : List String := ["ואידך", "לילה", "המשומר", "ובא", "מן", "המזיקין"]

def context11bp4 : List String := ["ר'", "יהושע", "אומר", "בניסן", "נגאלו", "בניסן", "עתידין", "ליגאל", "מנלן", "אמר", "קרא", "(שמות", "יב,", "מב)", "ליל", "שמורים", "ליל", "המשומר", "ובא", "מששת", "ימי", "בראשית"]
def context10bp10 : List String := ["תניא", "רבי", "אליעזר", "אומר", "בתשרי", "נברא", "העולם", "בתשרי", "נולדו", "אבות", "בתשרי", "מתו", "אבות", "בפסח", "נולד", "יצחק", "בראש", "השנה", "נפקדה", "שרה", "רחל", "וחנה", "בראש", "השנה", "יצא", "יוסף", "מבית", "האסורין"]
def context11ap1 : List String := ["בר\"ה", "בטלה", "עבודה", "מאבותינו", "במצרים", "בניסן", "נגאלו", "בתשרי", "עתידין", "ליגאל"]
def supports (reserved : Bool) := (reserved,!reserved)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context11bp4.drop 0).take 3 = ["ר'", "יהושע", "אומר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context10bp10.drop 0).take 4 = ["תניא", "רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 5 = ["לילה", "המשומר", "ובא", "מן", "המזיקין"]) ∧
    (((context11ap1.drop 5).take 5 = ["בניסן", "נגאלו", "בתשרי", "עתידין", "ליגאל"]) ∧ ((supports true).1 = true ∧ (supports false).2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (reserved : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 1 = ["ואידך"]) ∧
    (((context11ap1.drop 5).take 5 = ["בניסן", "נגאלו", "בתשרי", "עתידין", "ליגאל"]) ∧ ((supports reserved).2 = true → (supports reserved).1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases reserved <;> decide

end Talmud.TwoReadingsOfTheWatchedNight
