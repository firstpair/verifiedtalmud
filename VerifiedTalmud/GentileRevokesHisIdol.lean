import VerifiedTalmud.Catalog
/-! 52b:14. The flags mark that the revoker is a gentile and that the idol belongs to a gentile. A gentile revokes his own idol and his fellow’s; a Jew cannot revoke a gentile’s idol. The flags mark revoking the idol and revoking its accessories. Revoking the idol revokes its accessories; revoking only the accessories permits them while the idol stays forbidden. -/
namespace Talmud.GentileRevokesHisIdol
open Catalog

def words : List String := ["מתני׳", "עובד", "כוכבים", "מבטל", "עבודת", "כוכבים", "שלו", "ושל", "חבירו", "וישראל", "אין", "מבטל", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "המבטל", "עבודת", "כוכבים", "מבטל", "משמשיה", "ביטל", "משמשיה", "משמשין", "מותרין", "והיא", "אסורה:"]

abbrev canRevoke (revokerGentile idolOfGentile : Bool) : Bool := revokerGentile && idolOfGentile
abbrev accessoriesPermitted (revokedIdol revokedAccessories : Bool) : Bool := revokedIdol || revokedAccessories

theorem textualCase (o : Bool) :
    ((words.drop 1).take 8 = ["עובד", "כוכבים", "מבטל", "עבודת", "כוכבים", "שלו", "ושל", "חבירו"]) ∧
    (canRevoke true o = o ∧ canRevoke false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    ((words.drop 22).take 6 = ["ביטל", "משמשיה", "משמשין", "מותרין", "והיא", "אסורה:"]) ∧
    (accessoriesPermitted true false = true ∧ accessoriesPermitted false true = true ∧ accessoriesPermitted false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileRevokesHisIdol
