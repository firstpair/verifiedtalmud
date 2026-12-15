import VerifiedTalmud.Catalog
/-! 3:5:1. The first flag marks an animal that died, the second ḥallah that became impure. A dead animal may not be moved from its place. Neither the animal nor the impure ḥallah may be moved. -/
namespace Talmud.DeadAnimalNotMovedOnTheFestival
open Catalog

def words : List String := ["משנה:", "בְּהֵמָה", "שֶׁמֵּתָה", "לֹא", "יְזִיזֶנָּה", "מִמְּקוֹמָהּ.", "מַעֲשֶׂה", "שֶׁשָּׁאֲלוּ", "אֶת", "רִבִּי", "טַרְפוֹן", "עָלֶיהָ", "וְעַל", "הַחַלָּה", "שֶׁנִּטְמָאָה.", "וְנִכְנַס", "לְבֵית", "הַמִּדְרָשׁ", "וְשָׁאַל.", "אָמְרוּ", "לוֹ", "לֹא", "יְזִיזֵם", "מִמְּקוֹמָן:"]

abbrev mayMove (deadAnimal impureChallah : Bool) : Bool := !deadAnimal && !impureChallah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 9).take 2 = ["רִבִּי", "טַרְפוֹן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 1).take 4 = ["בְּהֵמָה", "שֶׁמֵּתָה", "לֹא", "יְזִיזֶנָּה"]) ∧
    (mayMove true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 19).take 4 = ["אָמְרוּ", "לוֹ", "לֹא", "יְזִיזֵם"]) ∧
    (mayMove false true = false ∧ mayMove true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeadAnimalNotMovedOnTheFestival
