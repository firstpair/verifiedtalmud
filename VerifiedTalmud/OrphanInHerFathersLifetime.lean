import VerifiedTalmud.Catalog
/-! 1:2:6. The flags mark a minor, a marriage arranged by her father, and a divorce since. A father’s marriage of his daughter is a Torah marriage, which repudiation cannot undo. The flags are as above. It speaks of a minor married off by her father and divorced, who is like an orphan in her father’s lifetime; a second marriage she can repudiate. Rebbi Huna (רבי הונא) is taken to be the Jerusalem Amora Rebbi Huna. -/
namespace Talmud.OrphanInHerFathersLifetime
open Catalog

def words : List String := ["בִּתּוֹ.", "וּבִתּוֹ", "מְמֵאֶנֶת.", "וְלֹא", "כְנִישּׂוּאֵי", "תוֹרָה", "הִיא.", "אֶת", "בִּתִּי", "נָתַתִּי", "לָאִישׁ", "הַזֶּה.", "רִבִּי", "הוּנָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "תִּיפְתָּר", "בִּקְטַנָּה", "שֶׁהִשִּׂיאָהּ", "אָבִיהָ", "וְנִתְגָּרְשָה.", "שֶׁהִיא", "כִיתוֹמָה", "בְחַיֵי", "אָבִיהָ."]

abbrev mayRefuse (minor marriedOffByFather divorced : Bool) := minor && (!marriedOffByFather || divorced)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 12).take 3 = ["רִבִּי", "הוּנָא", "בְשֵׁם"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (f d : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 5 = ["אֶת", "בִּתִּי", "נָתַתִּי", "לָאִישׁ", "הַזֶּה."]) ∧
    (mayRefuse true true false = false ∧ mayRefuse false f d = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 19).take 5 = ["תִּיפְתָּר", "בִּקְטַנָּה", "שֶׁהִשִּׂיאָהּ", "אָבִיהָ", "וְנִתְגָּרְשָה."]) ∧
    (mayRefuse true true true = true ∧ mayRefuse true false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OrphanInHerFathersLifetime
