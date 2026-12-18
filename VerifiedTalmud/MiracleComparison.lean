import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MiracleComparison
open Catalog

/- SOURCE: Taanit 18b:8–9.
MODELING: Formalize the brothers’ objection to inferring rescue from national affiliation. Treat both qualifications as tests of the precedent, not as sufficient causes of miracles. -/

def parallel (p : Person) (sameNation : Prop) (worthy : Prop) (fitRuler : Prop) := p=«luleyanus-and-pappas» ∧ sameNation ∧ worthy ∧ fitRuler

def attribution8 : List String := ["מאי", "טוריינוס", "אמרו", "כשבקש", "טוריינוס", "להרוג", "את", "לולינוס", "ופפוס", "אחיו", "בלודקיא", "אמר", "להם", "אם", "מעמו", "של", "חנניה", "מישאל", "ועזריה", "אתם", "יבא", "אלהיכם", "ויציל", "אתכם", "מידי", "כדרך", "שהציל", "את", "חנניה", "מישאל", "ועזריה", "מיד", "נבוכדנצר", "אמרו", "לו", "חנניה", "מישאל", "ועזריה", "צדיקים", "גמורין", "היו", "וראויין", "היו", "ליעשות", "להם", "נס", "ונבוכדנצר", "מלך", "הגון", "היה", "וראוי", "ליעשות", "נס", "על", "ידו"]

def participant (p : Person) : Bool :=
  if p = «trajanus» then decide ((attribution8.drop 0).take 2 = ["מאי", "טוריינוס"]) else
  if p = «hananiah-of-daniel» then decide ((attribution8.drop 15).take 2 = ["של", "חנניה"]) else
  if p = «mishael-of-daniel» then decide ((attribution8.drop 17).take 3 = ["מישאל", "ועזריה", "אתם"]) else
  if p = «azariah-of-daniel» then decide ((attribution8.drop 18).take 2 = ["ועזריה", "אתם"]) else
  if p = «nebuchadnezzar» then decide ((attribution8.drop 31).take 2 = ["מיד", "נבוכדנצר"]) else
  false

theorem blockedTransfer (sameNation : Prop) (worthy : Prop) (fitRuler : Prop) : (participant «trajanus» = true ∧
     participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «azariah-of-daniel» = true ∧
     participant «nebuchadnezzar» = true) ∧
    (sameNation → (¬parallel «luleyanus-and-pappas» sameNation worthy fitRuler ↔ ¬worthy ∨ ¬fitRuler)) := by
  refine ⟨by decide, ?_⟩
  unfold parallel at *
  grind

theorem independentObjection (sameNation : Prop) (worthy : Prop) : (participant «trajanus» = true ∧
     participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «azariah-of-daniel» = true ∧
     participant «nebuchadnezzar» = true) ∧
    (sameNation → (parallel «luleyanus-and-pappas» sameNation worthy True ↔ worthy)) := by
  refine ⟨by decide, ?_⟩
  unfold parallel at *
  grind

end Talmud.MiracleComparison
