import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16:8:3. The flags mark soft excrement and excrement that serves as chicken feed. Chicken feed would be a usable object rather than something to cover. He explains it of soft excrement, which is covered so that it is not smeared around, whether or not chickens would eat it. -/
namespace Talmud.RebbiUqbanSoftExcrement
open Catalog

def words : List String := ["וְעַל", "צוֹאָה", "שֶׁל", "קָטָן.", "וְלֹא", "מַאֲכָל", "תַּרְנוֹגַלִּין", "אִינּוּן.", "אָמַר", "רִבִּי", "עוקְבַּן.", "תִּיפְתָּר", "בְּאִילֵּין", "רַכִּיכָה.", "שֶׁלֹּא", "יָבוֹאוּ", "לִידֵי", "מֵירוּחַ."]

abbrev mayCover (soft chickenFeed : Bool) : Bool := soft || !chickenFeed

def inPassage (p : Person) : Bool :=
  if p = «rebbi-uqban» then decide ((words.drop 8).take 3 = ["אָמַר", "רִבִּי", "עוקְבַּן."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-uqban» = true ∧
     (words.drop 4).take 4 = ["וְלֹא", "מַאֲכָל", "תַּרְנוֹגַלִּין", "אִינּוּן."]) ∧
    (mayCover false c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rebbi-uqban» = true ∧
     (words.drop 11).take 7 = ["תִּיפְתָּר", "בְּאִילֵּין", "רַכִּיכָה.", "שֶׁלֹּא", "יָבוֹאוּ", "לִידֵי", "מֵירוּחַ."]) ∧
    (mayCover true c = true ∧ mayCover s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.RebbiUqbanSoftExcrement
