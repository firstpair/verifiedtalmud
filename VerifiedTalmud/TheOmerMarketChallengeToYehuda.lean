import VerifiedTalmud.Catalog
/-! 10b:20. Assume processing takes positive time and goods are ready at the offering. Then preparation started during the earlier period of restriction. The challenge concerns handling before permission. With positive durations for flour and toasted grain, each must have been started before opening. The observation does not establish premature consumption. -/
namespace Talmud.TheOmerMarketChallengeToYehuda
open Catalog

def words : List String := ["ומי", "גזר", "ר'", "יהודה", "דילמא", "אתי", "למיכל", "מיניה", "והא", "תנן", "משקרב", "העומר", "יוצאין", "ומוצאין", "שוקי", "ירושלים", "שהם", "מלאים", "קמח", "וקלי"]

abbrev ready118 (start duration opening : Nat) := start + duration ≤ opening

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (s d o : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["ומי", "גזר", "ר'", "יהודה", "דילמא", "אתי", "למיכל", "מיניה"] ∧
     (words.drop 10).take 4 = ["משקרב", "העומר", "יוצאין", "ומוצאין"]) ∧
    (0 < d → ready118 s d o → s < o) := by
  refine ⟨by decide, ?_⟩
  unfold ready118
  omega

theorem consequence (a b f g o : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 6 = ["שוקי", "ירושלים", "שהם", "מלאים", "קמח", "וקלי"]) ∧
    (0 < f → 0 < g → ready118 a f o → ready118 b g o → a < o ∧ b < o) := by
  refine ⟨by decide, ?_⟩
  unfold ready118
  omega

end Talmud.TheOmerMarketChallengeToYehuda
