import VerifiedTalmud.Catalog
/-! 152a:8. The exposition maps the image of the mill to a stomach that no longer grinds. The last four words give the reason. The next three-word citation introduces a bird. Its gloss turns the sound into a sign of easily interrupted sleep. -/
namespace Talmud.TheMillAndTheBirdInEcclesiastes
open Catalog

def words : List String := ["(קהלת", "יב,", "ד)", "וסגרו", "דלתים", "בשוק", "וגו'", "אלו", "נקביו", "של", "אדם", "בשפל", "קול", "הטחנה", "בשביל", "קורקבן", "שאינו", "טוחן", "ויקום", "לקול", "הצפור", "שאפילו", "צפור", "מנערתו", "משנתו", "וישחו", "כל", "בנות", "השיר", "שאפילו", "(קול", "שירים", "ושירות)", "דומות", "עליו", "כשוחה"]

abbrev mill266 := (words.drop 11).take 7
abbrev bird266 := (words.drop 18).take 7

theorem textualCase  :
    ((words.drop 11).take 7 = ["בשפל", "קול", "הטחנה", "בשביל", "קורקבן", "שאינו", "טוחן"]) ∧
    (mill266.drop 3 = ["בשביל","קורקבן","שאינו","טוחן"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["ויקום", "לקול", "הצפור", "שאפילו", "צפור", "מנערתו", "משנתו"]) ∧
    (bird266.take 3 = ["ויקום","לקול","הצפור"] ∧ bird266.drop 3 = ["שאפילו","צפור","מנערתו","משנתו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheMillAndTheBirdInEcclesiastes
