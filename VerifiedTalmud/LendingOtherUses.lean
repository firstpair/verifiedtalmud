import VerifiedTalmud.Catalog
/-! 5:10:2. REPLY Zeira gives a possible alternative use for each implement. The examples establish possibility only. -/
namespace Talmud.LendingOtherUses
open Catalog

inductive Tool where | sieve | screen | mill | oven deriving DecidableEq
inductive Use where | coins | sand | spices | flax deriving DecidableEq
def examples (p : Person) : List (Tool × Use) :=
  if p = «rav-zera» then [(.sieve,.coins),(.screen,.sand),(.mill,.spices),(.oven,.flax)] else []

theorem witness (t : Tool) : ∃ u, (t,u) ∈ examples «rav-zera» := by
  cases t
  · exact ⟨.coins,by decide⟩
  · exact ⟨.sand,by decide⟩
  · exact ⟨.spices,by decide⟩
  · exact ⟨.flax,by decide⟩

theorem unique (t s : Tool) (u : Use) (a : (t,u) ∈ examples «rav-zera») (b : (s,u) ∈ examples «rav-zera») :
    t = s := by simp [examples] at *; grind

def wording : List String := ["נָפָה", "לִסְפּוֹר", "בָּהּ", "מָעוֹת.", "כְּבָרָה", "לִכְבּוֹר", "בָּהּ", "חוֹל.", "רֵיחַיִם", "לִטְחוֹן", "בָּהּ", "סַמְמָנִין.", "תַּנּוּר", "לְהַטְמִין", "בּוֹ", "אוּנִּין", "שֶׁלְּפִשׁתָּן."]

def parse : List String → List (Tool × Use)
  | "נָפָה" :: "לִסְפּוֹר" :: "בָּהּ" :: "מָעוֹת." :: xs => (.sieve,.coins) :: parse xs
  | "כְּבָרָה" :: "לִכְבּוֹר" :: "בָּהּ" :: "חוֹל." :: xs => (.screen,.sand) :: parse xs
  | "רֵיחַיִם" :: "לִטְחוֹן" :: "בָּהּ" :: "סַמְמָנִין." :: xs => (.mill,.spices) :: parse xs
  | ["תַּנּוּר","לְהַטְמִין","בּוֹ","אוּנִּין","שֶׁלְּפִשׁתָּן."] => [(.oven,.flax)]
  | _ => []

theorem fromText : parse wording = examples «rav-zera» ∧ (parse wording).length = 4 ∧
    (parse wording).getLast? = some (.oven,.flax) := by decide

end Talmud.LendingOtherUses
