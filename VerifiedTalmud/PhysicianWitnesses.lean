import VerifiedTalmud.Catalog
import VerifiedTalmud.MoonPairs
/-! Rosh Hashanah 22a:3 and Jerusalem Rosh Hashanah 1:6:1.
SOURCE: Rabbi Yose's report of Toviyya's two hearings. MODEL: extract the
names of the two companions accepted and the two rejected at explicit
positions, preserving the pointed and unpointed spelling separately.
The shared father is explicit in the affirmative clauses. No inference
about the motives of either tribunal. -/
namespace Talmud.PhysicianWitnesses
open Catalog

def east : List String := ["בטוביה", "הרופא", "שראה", "את", "החדש", "בירושלים", "הוא", "ובנו", "ועבדו", "משוחרר", "וקבלו", "הכהנים", "אותו", "ואת", "בנו", "ופסלו", "את", "עבדו", "וכשבאו", "לפני", "בית", "דין", "קבלו", "אותו", "ואת", "עבדו", "ופסלו", "את", "בנו:"]
def west : List String := ["בְטוֹבִיָּה", "הָרוֹפֵא", "שֶׁרָאָה", "אֶת", "הַחֹדֶשׁ", "בִּירוּשָׁלִַם", "הוּא", "וּבְנוֹ", "וְעַבְדּוֹ", "הַמְשׁוּחְרָר", "וְקִיבְּלוּ", "הַכֹּהֲנִים", "אוֹתוֹ", "וְאֶת", "בְּנוֹ", "וּפָסְלוּ", "אֶת", "עַבְדּוֹ.", "וּכְשֶׁבָּאוּ", "לְבֵית", "דִּין", "קִיבְּלוּ", "אוֹתוֹ", "וְאֶת", "עַבְדּוֹ", "וּפָסְלוּ", "אֶת", "בְּנוֹ:"]

open MoonPairs
def who : Option String → Option Candidate
  | some "בנו" | some "בְּנוֹ" | some "בנו:" | some "בְּנוֹ:" => some .son
  | some "עבדו" | some "עַבְדּוֹ" | some "עַבְדּוֹ." => some .freed
  | _ => none

def subject (s : List String) : Option Person :=
  match s.take 2 with
  | ["בטוביה","הרופא"] | ["בְטוֹבִיָּה","הָרוֹפֵא"] => some «toviyya-the-physician»
  | _ => none

def pick (s : List String) (f : Forum) (yes : Bool) :=
  who s[match f,yes with
    | .priests,true => 14
    | .priests,false => 17
    | .court,true => if s.length=29 then 25 else 24
    | .court,false => if s.length=29 then 28 else 27]?

def record (p : Person) (s : List String) (f : Forum) (c : Candidate) :=
  subject s=some p ∧ (c=.father ∨ pick s f true=some c)

theorem subjects : subject east=some «toviyya-the-physician» ∧ subject west=some «toviyya-the-physician» ∧ east ≠ west := by decide

theorem agreement (f : Forum) (b : Bool) :
    pick east f b=pick west f b ∧ pick east f b ≠ none := by
  cases f <;> cases b <;> decide

theorem compareBoth (s : List String) (h : s=east ∨ s=west) (f : Forum) (c : Candidate) :
    record «toviyya-the-physician» s f c ↔ selected «rabbi-yose-b-chalafta» «toviyya-the-physician» f c := by
  rcases h with rfl|rfl <;> cases f <;> cases c <;>
    simp only [record,selected] <;> decide

theorem reject (s : List String) (h : s=east ∨ s=west) (f : Forum) (c : Candidate) :
    pick s f false=some c ↔ ¬record «toviyya-the-physician» s f c := by
  rcases h with rfl|rfl <;> cases f <;> cases c <;>
    unfold record <;> decide

theorem swap (f : Forum) (c : Candidate) :
    record «toviyya-the-physician» east f c ∧ ¬record «toviyya-the-physician» west (match f with
      | .priests => .court | .court => .priests) c ↔ pick west f true=some c := by
  cases f <;> cases c <;> unfold record <;> decide

end Talmud.PhysicianWitnesses
