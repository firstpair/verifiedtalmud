import VerifiedTalmud.Catalog
/-! 3:8:5. Record the acknowledgment in the direction the paragraph states it. The legal question about who must pursue whom is not modeled. Rabbi Elazar answers from the verse about the widow going up to the gate. Nothing here says he learned it from Rabbi Yoḥanan. -/
namespace Talmud.ElazarTaughtYohananYevama
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "בָּעֵי.", "בִּיבָמָה", "מִי", "מְרַדֵּף", "אַחַר", "מִי.", "הָתִיב", "רִבִּי", "לָעְזָר.", "וְהָכְתִיב", "וְעָלְתָה", "יְבִמְתּוֹ", "הַשַּׁעְרָה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "יָפֶה", "לִימְּדָנִי", "רִבִּי", "לָעְזָר."]

abbrev taughtBy (p : Person) : Option Person := if p = «rabbi-yochanan-b-napacha» then some «rabbi-elazar-b-pedat» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 1 = ["לָעְזָר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 18).take 4 = ["יָפֶה", "לִימְּדָנִי", "רִבִּי", "לָעְזָר."]) ∧
    (taughtBy «rabbi-yochanan-b-napacha» = some «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 3 = ["הָתִיב", "רִבִּי", "לָעְזָר."] ∧
     (words.drop 11).take 4 = ["וְהָכְתִיב", "וְעָלְתָה", "יְבִמְתּוֹ", "הַשַּׁעְרָה."]) ∧
    (taughtBy «rabbi-elazar-b-pedat» = none ∧ taughtBy «rabbi-yochanan-b-napacha» ≠ taughtBy «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarTaughtYohananYevama
