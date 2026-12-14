import VerifiedTalmud.Catalog
/-! 1:5:2. “Anything made from the vine” includes leaves and shoots; the first flag marks Rebbi Eliezer’s view, the second leaves or shoots. He is taken as the Tanna Rabbi Eliezer ben Hyrcanus, since the statement is a baraita. The fruit is forbidden on every view; only leaves and shoots depend on Rebbi Eliezer. -/
namespace Talmud.LeavesAndShootsForTheNazirite
open Catalog

def words : List String := ["הלכה:", "הֶעָלִים", "וְהַלּוּלָבִים.", "מַתְנִיתָא", "דְּלֹא", "כְרִבִּי", "אֱלִיעֶזֶר", "דְּתַנֵּי", "בְשֵׁם", "רִבִּי", "לִיעֶזֶר", "מִכֹּל", "אֲשֶׁר", "יֵעָשֶׂה", "מִגֶּפֶן", "הַיַּיִן", "מֵחַרְצַנִּים", "וְעַד", "זָג", "לֹא", "יֹאכֵל", "אַף", "הֶעָלִים", "וְהַלּוּלָבִין", "בְּמַשְׁמַע."]

abbrev forbiddenToNazir (eliezersView isLeafOrShoot : Bool) := !isLeafOrShoot || eliezersView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 3 = ["לִיעֶזֶר", "מִכֹּל", "אֲשֶׁר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 3 = ["אַף", "הֶעָלִים", "וְהַלּוּלָבִין"]) ∧
    (forbiddenToNazir true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["מַתְנִיתָא", "דְּלֹא", "כְרִבִּי", "אֱלִיעֶזֶר"]) ∧
    (forbiddenToNazir e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.LeavesAndShootsForTheNazirite
