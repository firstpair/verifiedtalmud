import VerifiedTalmud.Catalog
/-! 5:1:9. Version 1 says he is guilty, version 2 that it is permitted. The flag marks an act the baraita forbids; one who forbids cannot then permit. He holds the version “guilty”, the one consistent with the prohibition. -/
namespace Talmud.GuiltyOrPermittedAfterPlucking
open Catalog

def words : List String := ["תַנֵּי", "לֹא", "יִתְלוֹשׁ.", "עָבַר", "וְתָלַשׁ.", "אִית", "תַּנָּיֵי", "תַנִּי", "חַיָיב.", "אִית", "תַּנָּיֵי", "תַנִּי", "מוּתָּר.", "מָאן", "דְּאָמַר", "אָסוּר", "מַתִּיר.", "מָאן", "דְּאָמַר", "חַיָיב", "פָּטוּר.", "נִיחָא", "דְּלָא", "צוֹרְכָה", "דְּלָא", "מוּתָּר.", "רִבִּי", "שִׁמְעוֹן", "בֵּן", "לָקִישׁ", "אָמַר", "חַיָיב."]

abbrev consistentWith (version : Nat) (forbidden : Bool) : Bool := version == 1 || !forbidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֵּן", "לָקִישׁ", "אָמַר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 4 = ["מָאן", "דְּאָמַר", "אָסוּר", "מַתִּיר."]) ∧
    (consistentWith 2 true = false ∧ consistentWith 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֵּן", "לָקִישׁ", "אָמַר"]) ∧
    (consistentWith 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuiltyOrPermittedAfterPlucking
