import VerifiedTalmud.Catalog
/-! 2:3:8. Taken as a possible pair of exchange rules, Rabbi Elazar son of Rabbi Shimon’s opening comparison allows both legs via silver. Rabbi’s objection identifies the missing direct move. These clauses together give a counterexample to transitivity. In the two-step proposal alone, every legal two-step route must start with gold, pass through silver and end in copper. The passage goes on to distinguish other contexts. -/
namespace Talmud.ExchangeIsNotTransitive
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "כְּשֵׁם", "שֶׁמְּחַלְּלִין", "כֶּסֶף", "עַל", "נְחוֹשֶׁת", "כָּךְ", "מְחַלְּלִין", "זָהָב", "עַל", "הַכֶּסֶף.", "אָמַר", "לוֹ", "רִבִּי", "מִפְּנֵי", "מַה", "מְחַלְּלִין", "כֶּסֶף", "עַל", "נְחוֹשֶׁת", "שֶׁכֵּן", "מְחַלְּלִין", "כֶּסֶף", "עַל", "הַזָּהָב.", "וִיחַלְּלוּ", "זָהָב", "עַל", "הַכֶּסֶף.", "אֵין", "מְחַלְּלִין", "זָהָב", "עַל", "נְחוֹשֶׁת.", "אָמַר", "לוֹ", "רִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן", "שֶׁכֵּן", "מַעֲשֵׂר", "שֵׁינִי", "שֶּׁלְזָהָב", "מְחַלְּלִין", "אוֹתוֹ", "עַל", "הַמָּעוֹת", "שֶׁבִּירוּשָׁלֵם.", "מִדִּבְרֵי", "שְׁנֵיהֶן", "מְחַלְּלִין", "כֶּסֶף", "עַל", "כֶּסֶף", "וְאֵין", "מְחַלְּלִין", "כֶּסֶף", "עַל", "נְחוֹשֶׁת."]

inductive Metal where | gold | silver | copper deriving DecidableEq
open Metal
def permitted (a b : Metal) := (a,b) == (gold,silver) || (a,b) == (silver,copper)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 1).take 4 = ["רִבִּי", "לָעְזָר", "בֵּירִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabi» then decide ((words.drop 18).take 2 = ["רִבִּי", "מִפְּנֵי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 6).take 10 = ["כְּשֵׁם", "שֶׁמְּחַלְּלִין", "כֶּסֶף", "עַל", "נְחוֹשֶׁת", "כָּךְ", "מְחַלְּלִין", "זָהָב", "עַל", "הַכֶּסֶף."] ∧
     (words.drop 34).take 5 = ["אֵין", "מְחַלְּלִין", "זָהָב", "עַל", "נְחוֹשֶׁת."]) ∧
    (¬ (∀ a b c, permitted a b = true → permitted b c = true → permitted a c = true)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact Bool.false_ne_true (h gold silver copper (by decide) (by decide))

theorem consequence (a b c : Metal) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 21).take 4 = ["מְחַלְּלִין", "כֶּסֶף", "עַל", "נְחוֹשֶׁת"] ∧
     (words.drop 30).take 4 = ["וִיחַלְּלוּ", "זָהָב", "עַל", "הַכֶּסֶף."] ∧
     (words.drop 34).take 5 = ["אֵין", "מְחַלְּלִין", "זָהָב", "עַל", "נְחוֹשֶׁת."]) ∧
    ((permitted a b && permitted b c) = true ↔ a = gold ∧ b = silver ∧ c = copper) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ExchangeIsNotTransitive
