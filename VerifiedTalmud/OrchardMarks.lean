import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OrchardMarks
open Catalog

/- SOURCE: Jerusalem Maaser Sheni 5:1:1,3.
MODELING: Rank the ordinary markers in the order of durability
given in the explanation. Treat the handles for isolated trees as
a special marker for orlah following the English supplement. -/

inductive Site where | fourth | orlah | grave deriving DecidableEq
inductive Mark where | earth | shard | lime | handle deriving DecidableEq

def signal (teacher : Person) (s : Site) (isolated : Bool) (m : Mark) :=
  teacher = «rebbi-halaphta-b-shal» ∧
    m = match s with
      | .fourth => .earth
      | .grave => .lime
      | .orlah => if isolated then .handle else .shard

def attribution1 : List String := ["משנה:", "כֶּרֶם", "רְבָעִי", "מְצַיְינִים", "אוֹתוֹ", "בְקוֹזְזוֹת", "אֲדָמָה", "וְשֶׁל", "עָרְלָה", "בְחַרְסִית", "וְשֶׁל", "קְבָרוֹת", "בְּסִיד", "וּמַמְחֶה", "וְשׁוֹפֵךְ.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "בַּמֶּה", "דְבָרִים", "אֲמוּרִים", "בַּשְּׁבִיעִית", "וְהַצְּנוּעִין", "מַנִּיחִין", "אֶת", "הַמָּעוֹת", "וְאוֹמֵר", "כָּל", "הַנִּלְקָט", "מִזֶּה", "מְחוּלָּל", "עַל", "הַמָּעוֹת", "הָאֵלּוּ."]
def attribution2 : List String := ["הלכה:", "זוּנָא", "שָׁאַל", "לְרִבִּי", "מַה", "נִיתְנֵי.", "כֶּרֶם", "רְבָעִי", "אוֹ", "נֶטַע", "רְבָעִי.", "אָמַר", "לוֹן", "פֻּקּוּן", "שְׁאָלוּן", "לְרִבִּי", "יִצְחָק", "רוֹבָא", "דְּבָחַנִת", "לֵיהּ", "כָּל", "מַתְנִיתָא.", "נַפְקוּן", "וְשָׁאֲלוּן", "לֵיהּ.", "אָמַר", "לוֹן", "קַדְמִיָּא", "כֶּרֶם", "רְבָעִי", "וְתִינְיָינָא", "נֶטַע", "רְבָעִי.", "רִבִּי", "זְעִירָא", "קָבַל", "לְסַבַּיָּא", "דִהֲווֹן", "בְּיוֹמוֹי", "דְּרִבִּי", "יִצְחָק", "רוֹבָא", "דְּלָא", "בָחֲנוּן", "כָּל", "מַתְנִיָיתָא", "מִינֵיהּ."]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution1.drop 16).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rebbi-zenon» then decide ((attribution2.drop 1).take 1 = ["זוּנָא"]) else
  if p = «rabi» then decide ((attribution2.drop 2).take 2 = ["שָׁאַל", "לְרִבִּי"]) else
  if p = «rebbi-isaac-ruba» then decide ((attribution2.drop 14).take 4 = ["שְׁאָלוּן", "לְרִבִּי", "יִצְחָק", "רוֹבָא"]) else
  if p = «rav-zera» then decide ((attribution2.drop 33).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem identify (s t : Site) (a b : Bool) (m : Mark)
    (x : signal «rebbi-halaphta-b-shal» s a m)
    (y : signal «rebbi-halaphta-b-shal» t b m) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rebbi-zenon» = true ∧
     participant «rabi» = true ∧
     participant «rebbi-isaac-ruba» = true ∧
     participant «rav-zera» = true) ∧
    (s = t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> cases a <;> cases b <;> simp_all [signal]

theorem isolation (s : Site) :
    (∀ m, signal «rebbi-halaphta-b-shal» s true m ↔
       signal «rebbi-halaphta-b-shal» s false m) ↔ s ≠ .orlah := by
  cases s with
  | orlah =>
    constructor
    · intro h
      have := h .handle
      simp [signal] at this
    · simp
  | _ => simp [signal]

theorem order (earth shard lime : Nat) (h : earth < shard) (k : shard < lime) :
    (∀ other, earth < other → other < lime → other = shard) ↔ lime = earth+2 := by
  constructor
  · intro q
    have := q (earth+1) (by omega) (by omega)
    have := q (lime-1) (by omega) (by omega)
    omega
  · intros
    omega

theorem middle (earth lime : Nat) :
    (∃ shard, earth < shard ∧ shard < lime) ↔ earth+2 ≤ lime := by
  exact ⟨fun ⟨_,h⟩ => by omega,fun h => ⟨earth+1,by omega⟩⟩

end Talmud.OrchardMarks
