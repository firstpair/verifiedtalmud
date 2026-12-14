import VerifiedTalmud.Catalog
/-! 4:7:5. The first flag marks a bastard, the second Rebbi Judah’s view, which extends “anybody” to bastards. The Tanna Rabbi Judah bar Ilai is meant. One does not investigate about libation wine: the first flag marks libation-wine doubts, the second Rebbi Judah’s view. -/
namespace Talmud.EvenBastardsJudgeMoneyMatters
open Catalog

def words : List String := ["הַכֹּל", "כְּשֵׁירִין", "לָדוּן", "דִּינֵי", "מָמוֹנוֹת.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "אֲפִילוּ", "מַמְזֵירִין.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "אֵין", "מְדַקְדְּקִין", "בְּיַיִן", "נֶסֶךְ."]

abbrev mayJudgeMoney (bastard judah : Bool) : Bool := !bastard || judah
abbrev investigates (libationWine judah : Bool) : Bool := libationWine && !judah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר.", "אֲפִילוּ"]) else
  false

theorem textualCase (b j : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 5 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר.", "אֲפִילוּ", "מַמְזֵירִין."]) ∧
    (mayJudgeMoney b j = true ↔ (b = false ∨ j = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases j <;> decide

theorem consequence (w j : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 4 = ["אֵין", "מְדַקְדְּקִין", "בְּיַיִן", "נֶסֶךְ."]) ∧
    (investigates w j = true ↔ (w = true ∧ j = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases j <;> decide

end Talmud.EvenBastardsJudgeMoneyMatters
