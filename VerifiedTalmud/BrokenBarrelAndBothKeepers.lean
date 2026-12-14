import VerifiedTalmud.Catalog
/-! 6:6:1. Both an unpaid and a paid keeper swear and are free. The flags mark each kind of keeper. A paid keeper cannot free himself by oath, since he answers for loss. The first flag marks a keeper, the second a paid one. -/
namespace Talmud.BrokenBarrelAndBothKeepers
open Catalog

def words : List String := ["משנה:", "הַמַּעֲבִיר", "חָבִית", "מִמָּקוֹם", "לְמָקוֹם", "וְנִשְׁבְּרָה", "בֵּין", "שׁוֹמֵר", "הִנָּם", "בֵּין", "שׁוֹמֵר", "שָׂכָר", "יִישָּׁבֵעַ.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "זֶה", "וְזֶה", "יִשָּׁבֵעַ", "וְתָמֵיהַּ", "אֲנִי", "אִם", "יְכוֹלִין", "זֶה", "וְזֶה", "לְהִישָּׁבֵעַ."]

abbrev tannaSwears (unpaidKeeper paidKeeper : Bool) := unpaidKeeper || paidKeeper
abbrev eliezerSwears (keeper paid : Bool) := keeper && !paid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 3 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 7 = ["בֵּין", "שׁוֹמֵר", "הִנָּם", "בֵּין", "שׁוֹמֵר", "שָׂכָר", "יִישָּׁבֵעַ."]) ∧
    (tannaSwears u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 7 = ["וְתָמֵיהַּ", "אֲנִי", "אִם", "יְכוֹלִין", "זֶה", "וְזֶה", "לְהִישָּׁבֵעַ."]) ∧
    (eliezerSwears true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BrokenBarrelAndBothKeepers
